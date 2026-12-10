import TYSemigroups.AdjoinedUnitCategory
import TYSemigroups.BraidingChannels

/-! # The tensor product of the two summands in Proposition 3C.9

The two factors record the space in the new unit degree and the graded
family in the old TY category. Two pairs have tensor blocks `V ⊗ W` in the
new degree and `V ⊗ Y`, `X ⊗ W`, and the old TY tensor `X ⊗ Y` in the old degrees. All indices below are copy
indices of the actual tensor, so they include the choice of fusion vertex.
-/

open CategoryTheory
namespace TYSemigroups.AdjoinedUnit
open Diagram
open scoped AdjoinedUnit
universe u v
variable {A : Type u} [CommGroup A] [Fintype A]

local notation "J" => ideal A
local notation "J₀" => GroupIdeal.whole A
local notation "new" => (some (1 : WithOne A))

/-- Adjoining a unit introduces no new fusion channel between two old labels. -/
theorem mem_outputs_oldLabel (x y t : Option A) :
    oldLabel A t ∈ outputs J (oldLabel A x) (oldLabel A y) ↔ t ∈ outputs J₀ x y := by
  classical
  cases x <;> cases y <;> cases t <;>
    simp [outputs, FusionRules.simple, oldLabel, ideal, GroupIdeal.whole, ← WithOne.coe_mul]

omit [CommGroup A] [Fintype A] in
private theorem old_ne_new (x : Option A) : oldLabel A x ≠ new := by
  cases x <;> simp [oldLabel, WithOne.coe_ne_one]

/-- Tensoring two old copies cannot produce the new unit. -/
theorem new_not_mem_outputs_oldLabel (x y : Option A) :
    new ∉ outputs J (oldLabel A x) (oldLabel A y) := by
  classical
  cases x <;> cases y <;>
    simp [outputs, FusionRules.simple, oldLabel, ideal, ← WithOne.coe_mul, WithOne.coe_ne_one]

private theorem mem_new_left (s t : Option (WithOne A)) :
    t ∈ outputs J new s ↔ t = s := by
  classical
  cases s <;> simp [outputs, FusionRules.simple]

private theorem mem_new_right (s t : Option (WithOne A)) :
    t ∈ outputs J s new ↔ t = s := by
  classical
  cases s <;> simp [outputs, FusionRules.simple]

/-- Induction over the new unit and the old simples, including the red simple. -/
@[elab_as_elim] private def labelCases {motive : Option (WithOne A) → Sort*}
    (atNew : motive new) (atOld : ∀ x, motive (oldLabel A x)) : ∀ x, motive x
  | none => atOld none
  | some none => atNew
  | some (some a) => atOld (some a)

variable (X Y : Option (WithOne A) → Type u)

/-- The only two children leading to the new unit are two copies of the new unit. -/
def newTensorCopies : X new × Y new ≃ FusionCopies J X Y new where
  toFun := fun ij => ⟨new, new, ij.1, ij.2, (mem_new_left new new).2 rfl⟩
  invFun := by
    rintro ⟨x,y,i,j,h⟩
    induction x using labelCases with
    | atNew =>
      obtain rfl := (mem_new_left y new).1 h
      exact (i,j)
    | atOld x =>
      induction y using labelCases with
      | atNew => exact False.elim (old_ne_new x ((mem_new_right _ _).1 h).symm)
      | atOld y => exact False.elim (new_not_mem_outputs_oldLabel x y h)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,y,i,j,h⟩
    induction x using labelCases with
    | atNew =>
      obtain rfl := (mem_new_left y new).1 h
      rfl
    | atOld x =>
      induction y using labelCases with
      | atNew => exact False.elim (old_ne_new x ((mem_new_right _ _).1 h).symm)
      | atOld y => exact False.elim (new_not_mem_outputs_oldLabel x y h)

omit [CommGroup A] [Fintype A] in
private theorem oldLabel_injective : Function.Injective (oldLabel A) := by
  rintro (_|a) (_|b) h <;> simp_all [oldLabel]

/-- At an old output the three summands are, in order, new–old, old–new,
and the old TY tensor product with its original fusion vertex. -/
abbrev OldTensorCopies {U V : Type u} (X₀ Y₀ : Option A → Type u) (t : Option A) :=
  (U × Y₀ t) ⊕ (X₀ t × V) ⊕ FusionCopies J₀ X₀ Y₀ t

private def embedOldTensorCopy (t : Option A) :
    OldTensorCopies (U := X new) (V := Y new) (X ∘ oldLabel A) (Y ∘ oldLabel A) t →
      FusionCopies J X Y (oldLabel A t)
  | .inl ij => ⟨new, _, ij.1, ij.2, (mem_new_left _ _).2 rfl⟩
  | .inr (.inl ij) => ⟨_, new, ij.1, ij.2, (mem_new_right _ _).2 rfl⟩
  | .inr (.inr c) => ⟨oldLabel A c.leftRoot, oldLabel A c.rightRoot, c.leftTree, c.rightTree,
      (mem_outputs_oldLabel _ _ _).2 c.allowed⟩

private def extractOldTensorCopy (t : Option A) :
    FusionCopies J X Y (oldLabel A t) →
      OldTensorCopies (U := X new) (V := Y new) (X ∘ oldLabel A) (Y ∘ oldLabel A) t := by
  rintro ⟨x,y,i,j,h⟩
  induction x using labelCases with
  | atNew =>
    obtain rfl := (mem_new_left y _).1 h
    exact .inl (i,j)
  | atOld x =>
    induction y using labelCases with
    | atNew =>
      obtain rfl := oldLabel_injective ((mem_new_right _ _).1 h)
      exact .inr (.inl (i,j))
    | atOld y =>
      exact .inr (.inr ⟨x, y, i, j, (mem_outputs_oldLabel _ _ _).1 h⟩)

/-- The old-degree comparison, including the inverse on every binary vertex. -/
def oldTensorCopies (t : Option A) :
    OldTensorCopies (U := X new) (V := Y new) (X ∘ oldLabel A) (Y ∘ oldLabel A) t ≃
      FusionCopies J X Y (oldLabel A t) where
  toFun := embedOldTensorCopy X Y t
  invFun := extractOldTensorCopy X Y t
  left_inv := by
    rintro (⟨i,j⟩ | ⟨i,j⟩ | ⟨x,y,i,j,h⟩)
    · rfl
    · cases t <;> rfl
    · cases x <;> cases y <;> rfl
  right_inv := by
    rintro ⟨x,y,i,j,h⟩
    induction x using labelCases with
    | atNew =>
      obtain rfl := (mem_new_left y _).1 h
      rfl
    | atOld x =>
      induction y using labelCases with
      | atNew =>
        obtain rfl := oldLabel_injective ((mem_new_right _ _).1 h)
        cases t <;> rfl
      | atOld y =>
        cases x <;> cases y <;> rfl

variable {k : Type v} [Field k]
private abbrev ProductFamilies := ChannelFamily.{u} PUnit.{u+1} k × ChannelFamily.{u} (Option A) k

/-- Object tensor specified intrinsically on the two summands of Vec ⊕ TY. -/
noncomputable def pairTensor (P Q : ProductFamilies (A := A) (k := k)) :
    ProductFamilies (A := A) (k := k) :=
  (⟨fun _ => P.1.index PUnit.unit × Q.1.index PUnit.unit⟩,
   ⟨fun t => OldTensorCopies (U := P.1.index PUnit.unit) (V := Q.1.index PUnit.unit)
      P.2.index Q.2.index t⟩)

/-- Degree-preserving comparison of the specified four summands with the
ambient tensor, for arbitrary families and arbitrary multiplicities. -/
noncomputable def splitTensorIso (P Q : ChannelFamily.{u} (Option (WithOne A)) k) :
    pairTensor ((split A k).obj P) ((split A k).obj Q) ≅
      (split A k).obj (familyTensor J P Q) :=
  Iso.prod (channelIsoOfCopies (fun _ => newTensorCopies P.index Q.index))
    (channelIsoOfCopies (fun t => oldTensorCopies P.index Q.index t))

private noncomputable def kroneckerColumn {L R T : Type*}
    [Fintype L] [Fintype R] [Fintype T] (place : L → R → T)
    (f : L → k) (g : R → k) : T → k :=
  ∑ i, ∑ j, (f i * g j) • Pi.basisFun k T (place i j)

/-- The block tensor map. Each Kronecker product retains its summand and,
in the old–old summand, its original TY vertex. -/
noncomputable def pairTensorMap {P Q P' Q' : ProductFamilies (A := A) (k := k)}
    (f : P ⟶ P') (g : Q ⟶ Q') : pairTensor P Q ⟶ pairTensor P' Q' :=
  (fun _ => (Pi.basisFun k _).constr k (fun ij =>
    kroneckerColumn Prod.mk (f.1 _ (Pi.basisFun k _ ij.1)) (g.1 _ (Pi.basisFun k _ ij.2))),
   fun t => (Pi.basisFun k _).constr k (fun c => match c with
    | .inl (i,j) => kroneckerColumn (fun l r => .inl (l,r))
        (f.1 _ (Pi.basisFun k _ i)) (g.2 t (Pi.basisFun k _ j))
    | .inr (.inl (i,j)) => kroneckerColumn (fun l r => .inr (.inl (l,r)))
        (f.2 t (Pi.basisFun k _ i)) (g.1 _ (Pi.basisFun k _ j))
    | .inr (.inr c) => kroneckerColumn
        (fun l r => .inr (.inr ⟨c.leftRoot,c.rightRoot,l,r,c.allowed⟩))
        (f.2 _ (Pi.basisFun k _ c.leftTree)) (g.2 _ (Pi.basisFun k _ c.rightTree))))

private theorem copies_iso_basis {L : Type*} {P Q : ChannelFamily.{u} L k}
    (e : ∀ r, P.index r ≃ Q.index r) (r : L) (i : P.index r) :
    (channelIsoOfCopies e).hom r (Pi.basisFun k _ i) = Pi.basisFun k _ (e r i) := by
  classical
  funext j
  change Pi.basisFun k _ i ((e r).symm j) = _
  simp [Pi.basisFun_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- On a new-degree basis vector the comparison simply restores the two child labels. -/
theorem splitTensorIso_new_basis (P Q : ChannelFamily.{u} (Option (WithOne A)) k)
    (r : PUnit.{u+1}) (c : P.index new × Q.index new) :
    (splitTensorIso P Q).hom.1 r (Pi.basisFun k _ c) =
      Pi.basisFun k _ (newTensorCopies P.index Q.index c) :=
  copies_iso_basis (P := (pairTensor ((split A k).obj P) ((split A k).obj Q)).1)
    (Q := ((split A k).obj (familyTensor J P Q)).1) (fun _ => newTensorCopies P.index Q.index) r c

/-- The old-degree comparison restores the two labels and the indicated binary vertex. -/
theorem splitTensorIso_old_basis (P Q : ChannelFamily.{u} (Option (WithOne A)) k)
    (t : Option A) (c : OldTensorCopies (U := P.index new) (V := Q.index new)
      (P.index ∘ oldLabel A) (Q.index ∘ oldLabel A) t) :
    (splitTensorIso P Q).hom.2 t (Pi.basisFun k _ c) =
      Pi.basisFun k _ (oldTensorCopies P.index Q.index t c) :=
  copies_iso_basis (P := (pairTensor ((split A k).obj P) ((split A k).obj Q)).2)
    (Q := ((split A k).obj (familyTensor J P Q)).2) _ t c

/-- The comparison intertwines arbitrary morphisms, including off-diagonal
changes of multiplicity basis within any old simple. -/
theorem splitTensorIso_natural {P Q P' Q' : ChannelFamily.{u} (Option (WithOne A)) k}
    (f : P ⟶ P') (g : Q ⟶ Q') :
    pairTensorMap ((split A k).map f) ((split A k).map g) ≫ (splitTensorIso P' Q').hom =
      (splitTensorIso P Q).hom ≫ (split A k).map (familyTensorMap J f g) := by
  classical
  apply Prod.ext
  · funext r
    apply (Pi.basisFun k _).ext
    rintro ⟨i,j⟩
    change (splitTensorIso P' Q').hom.1 r ((pairTensorMap ((split A k).map f) ((split A k).map g)).1 r (Pi.basisFun k _ (i,j))) =
      familyTensorMap J f g new ((splitTensorIso P Q).hom.1 r (Pi.basisFun k _ (i,j)))
    simp only [pairTensorMap, Basis.constr_basis, kroneckerColumn, map_sum, map_smul,
      splitTensorIso_new_basis, splitTensorIso_old_basis, Braiding.tensor_column_sum]
    rfl
  · funext t
    apply (Pi.basisFun k _).ext
    intro c
    change (splitTensorIso P' Q').hom.2 t ((pairTensorMap ((split A k).map f) ((split A k).map g)).2 t (Pi.basisFun k _ c)) =
      familyTensorMap J f g (oldLabel A t) ((splitTensorIso P Q).hom.2 t (Pi.basisFun k _ c))
    rcases c with ⟨i,j⟩ | ⟨i,j⟩ | ⟨x,y,i,j,h⟩ <;>
      simp only [pairTensorMap, Basis.constr_basis, kroneckerColumn, map_sum, map_smul,
        splitTensorIso_new_basis, splitTensorIso_old_basis, Braiding.tensor_column_sum] <;> rfl

private theorem channelFamily_ext {L : Type*} {P Q : ChannelFamily.{u} L k}
    (h : P.index = Q.index) : P = Q := by
  cases P with | mk i =>
    cases Q with | mk j =>
      change i = j at h
      subst j
      congr 1
      exact Subsingleton.elim _ _

/-- Restore a pair of graded families by keeping its specified copy indices
at each of the disjoint degrees. -/
def restorePair (P : ProductFamilies (A := A) (k := k)) : ChannelFamily.{u} (Option (WithOne A)) k where
  index := labelCases (P.1.index PUnit.unit) P.2.index
  finiteIndex := by
    intro r
    cases r with
    | none => exact P.2.finiteIndex none
    | some s =>
      induction s using WithOne.recOneCoe with
      | one => exact P.1.finiteIndex PUnit.unit
      | coe a => exact P.2.finiteIndex (some a)

omit [CommGroup A] [Fintype A] in
theorem split_restorePair (P : ProductFamilies (A := A) (k := k)) :
    (split A k).obj (restorePair P) = P := by
  apply Prod.ext (channelFamily_ext ?_) (channelFamily_ext ?_)
  · funext ⟨⟩
    rfl
  · funext t
    cases t <;> rfl

omit [CommGroup A] [Fintype A] in
theorem restorePair_split (X : ChannelFamily.{u} (Option (WithOne A)) k) :
    restorePair ((split A k).obj X) = X := by
  apply channelFamily_ext
  funext t
  rcases t with _ | (_|a) <;> rfl

omit [CommGroup A] [Fintype A] in
/-- The split functor is surjective on the objects of the coordinate model. -/
theorem split_obj_surjective : Function.Surjective (split A k).obj :=
  fun P => ⟨restorePair P, split_restorePair P⟩

theorem pairTensorMap_id (P Q : ProductFamilies (A := A) (k := k)) :
    pairTensorMap (𝟙 P) (𝟙 Q) = 𝟙 (pairTensor P Q) := by
  obtain ⟨X,rfl⟩ := split_obj_surjective P
  obtain ⟨Y,rfl⟩ := split_obj_surjective Q
  apply (cancel_mono (splitTensorIso X Y).hom).mp
  simpa only [Functor.map_id, familyTensorMap_id, Category.id_comp, Category.comp_id] using
    splitTensorIso_natural (𝟙 X) (𝟙 Y)

theorem pairTensorMap_comp {P Q P' Q' P'' Q'' : ProductFamilies (A := A) (k := k)}
    (f : P ⟶ P') (g : Q ⟶ Q') (f' : P' ⟶ P'') (g' : Q' ⟶ Q'') :
    pairTensorMap (f ≫ f') (g ≫ g') = pairTensorMap f g ≫ pairTensorMap f' g' := by
  obtain ⟨X,rfl⟩ := split_obj_surjective P
  obtain ⟨Y,rfl⟩ := split_obj_surjective Q
  obtain ⟨X',rfl⟩ := split_obj_surjective P'
  obtain ⟨Y',rfl⟩ := split_obj_surjective Q'
  obtain ⟨X'',rfl⟩ := split_obj_surjective P''
  obtain ⟨Y'',rfl⟩ := split_obj_surjective Q''
  obtain ⟨a,rfl⟩ := (split A k).map_surjective f
  obtain ⟨b,rfl⟩ := (split A k).map_surjective g
  obtain ⟨a',rfl⟩ := (split A k).map_surjective f'
  obtain ⟨b',rfl⟩ := (split A k).map_surjective g'
  apply (cancel_mono (splitTensorIso X'' Y'').hom).mp
  rw [← Functor.map_comp, ← Functor.map_comp, splitTensorIso_natural, familyTensorMap_comp,
    Functor.map_comp, Category.assoc, splitTensorIso_natural, ← Category.assoc,
    ← splitTensorIso_natural, Category.assoc]

end TYSemigroups.AdjoinedUnit
