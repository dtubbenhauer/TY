import TYSemigroups.SemigroupalBraiding
import TYSemigroups.NonunitalObstruction
import TYSemigroups.FamilyAssociatorEntries

/-! Binary vertices determine every natural crossing between tensor products of
finite channel families. This includes arbitrary multiplicities at each root. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
variable (I : GroupIdeal A S) {χ : TYBicharacter A k} {τ : k} {H : (Fintype.card A : k) * τ^2 = 1}
local notation "T" => channelSemigroupal I χ H
local notation "Fam" => ChannelFamily (Option S) k

noncomputable def strand (x : Option S) (k : Type*) [Field k] : ChannelFamily.{u} (Option S) k := by
  classical
  exact ⟨fun r => ULift.{u} (PLift (r=x))⟩

def strandVertex {x y t : Option S} (h : t ∈ outputs I x y) :
    FusionCopies I (strand x k).index (strand y k).index t := ⟨x,y,⟨⟨rfl⟩⟩,⟨⟨rfl⟩⟩,h⟩

omit [Fintype S] in
private theorem vertex_unique {x y t : Option S} (h : t ∈ outputs I x y)
    (d : FusionCopies I (strand x k).index (strand y k).index t) :
    d = strandVertex I h := by
  obtain ⟨x',y',⟨⟨hx⟩⟩,⟨⟨hy⟩⟩,h'⟩ := d
  subst x'
  subst y'
  rfl

theorem commutative_of_crossing (c : (T).Crossing) (s t : S) : s*t=t*s := by
  let x := strand (some s) k
  let y := strand (some t) k
  let h : some (s*t) ∈ outputs I (some s) (some t) := by simp [outputs,FusionRules.simple]
  have hn := Fintype.card_pos_iff.mpr (⟨strandVertex (k := k) I h⟩ :
    Nonempty ((familyTensor I x y).index (some (s*t))))
  erw [card_index_of_channelIso (c.app x y) (some (s*t))] at hn
  obtain ⟨⟨l,r,⟨⟨hl⟩⟩,⟨⟨hr⟩⟩,ok⟩⟩ := Fintype.card_pos_iff.mp hn
  subst l
  subst r
  simpa [outputs,FusionRules.simple] using ok

def swapAllowed (hc : ∀ s t : S, s*t=t*s) {x y t : Option S} (h : t ∈ outputs I x y) :
    t ∈ outputs I y x := by
  cases x <;> cases y <;> first | exact h | simpa [outputs,FusionRules.simple,hc] using h

abbrev Weights (k : Type*) [Field k] := ∀ (x y t : Option S), t ∈ outputs I x y → kˣ

def swapCopy (hc : ∀ s t : S, s*t=t*s) {X Y : Option S → Type*} {t : Option S}
    (c : FusionCopies I X Y t) : FusionCopies I Y X t :=
  ⟨c.rightRoot,c.leftRoot,c.rightTree,c.leftTree,swapAllowed I hc c.allowed⟩

noncomputable def weightedMap (hc : ∀ s t : S, s*t=t*s) (w : Weights I k) (X Y : Fam) :
    familyTensor I X Y ⟶ familyTensor I Y X := fun _ =>
  (Pi.basisFun k _).constr k fun c => (w _ _ _ c.allowed : k) • Pi.basisFun k _ (swapCopy I hc c)

@[simp] theorem weightedMap_col (hc : ∀ s t : S, s*t=t*s) (w : Weights I k)
    {X Y : Fam} {t} (c : FusionCopies I X.index Y.index t) :
    weightedMap I hc w X Y t (Pi.basisFun k (FusionCopies I X.index Y.index t) c) =
      (w _ _ _ c.allowed : k) • Pi.basisFun k _ (swapCopy I hc c) := Basis.constr_basis _ _ _ _

def reverseWeights (hc : ∀ s t : S, s*t=t*s) (w : Weights I k) : Weights I k :=
  fun _ _ _ h => (w _ _ _ (swapAllowed I hc h))⁻¹

private theorem weightedMap_cancel (hc : ∀ s t : S, s*t=t*s) (w : Weights I k) (X Y : Fam) :
    weightedMap I hc w X Y ≫ weightedMap I hc (reverseWeights I hc w) Y X = 𝟙 _ := by
  funext t
  apply (Pi.basisFun k _).ext
  intro c
  change weightedMap I hc _ Y X t (weightedMap I hc w X Y t (Pi.basisFun k (FusionCopies I X.index Y.index t) c)) = Pi.basisFun k _ c
  rw [weightedMap_col I hc w (X := X) (Y := Y) c, map_smul]
  rw [weightedMap_col I hc _ (X := Y) (Y := X) (swapCopy I hc c), smul_smul]
  simp [reverseWeights,swapCopy]
  rfl

theorem tensor_column_sum {X Y X' Y' : Fam} (f : X ⟶ X') (g : Y ⟶ Y') {t}
    (c : FusionCopies I X.index Y.index t) :
    familyTensorMap I f g t (Pi.basisFun k (FusionCopies I X.index Y.index t) c) =
      ∑ i, ∑ j, (f _ (Pi.basisFun k _ c.leftTree) i * g _ (Pi.basisFun k _ c.rightTree) j) •
        Pi.basisFun k _ (⟨c.leftRoot,c.rightRoot,i,j,c.allowed⟩ : FusionCopies I X'.index Y'.index t) := by
  classical
  let D := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X.index Y.index t)
  have h : D.symm (Pi.basisFun k _ c) = Finsupp.single c 1 := by
    apply D.injective
    simp [D, Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I f g t (D.symm _)) = _
  erw [h, tensorCopiesMap_single]
  simp only [map_sum, map_smul,
    Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]

/-- A multiplicity-free crossing on vertices extends naturally to arbitrary
maps of finite families, by the tensor product formula on each copy. -/
noncomputable def weightedCrossing (hc : ∀ s t : S, s*t=t*s) (w : Weights I k) : (T).Crossing where
  app X Y := {
    hom := weightedMap I hc w X Y
    inv := weightedMap I hc (reverseWeights I hc w) Y X
    hom_inv_id := weightedMap_cancel I hc w X Y
    inv_hom_id := by
      simpa [reverseWeights] using weightedMap_cancel I hc (reverseWeights I hc w) Y X }
  natural {X Y X' Y'} f g := by
    funext t
    apply (Pi.basisFun k _).ext
    intro c
    change weightedMap I hc w X' Y' t (familyTensorMap I f g t (Pi.basisFun k (FusionCopies I X.index Y.index t) c)) =
      familyTensorMap I g f t (weightedMap I hc w X Y t (Pi.basisFun k _ c))
    rw [tensor_column_sum I f g c]
    erw [weightedMap_col I hc w (X := X) (Y := Y) c, map_smul, tensor_column_sum I g f (swapCopy I hc c)]
    rw [Finset.sum_comm]
    simp only [map_sum, map_smul, weightedMap_col, Finset.smul_sum, smul_smul, swapCopy]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

private noncomputable def inclusion {x : Option S} {X : Fam} (i : X.index x) : strand x k ⟶ X :=
  fun _ => (Pi.basisFun k _).constr k fun a => Pi.basisFun k _ (a.down.down.symm ▸ i)

private theorem tensor_inclusion {x y t : Option S} (h : t ∈ outputs I x y)
    {X Y : Fam} (i : X.index x) (j : Y.index y) :
    familyTensorMap I (inclusion i) (inclusion j) t (Pi.basisFun k _ (strandVertex I h)) =
      Pi.basisFun k _ (⟨x,y,i,j,h⟩ : FusionCopies I X.index Y.index t) := by
  classical
  erw [tensor_column_sum I (inclusion i) (inclusion j) (strandVertex I h)]
  simp only [strandVertex, inclusion, Basis.constr_basis]
  simp [Pi.basisFun_apply, Pi.single_apply, ite_mul, mul_ite]

private noncomputable def scalar (c : (T).Crossing) {x y t : Option S} (h : t ∈ outputs I x y) : k :=
  (c.app (strand x k) (strand y k)).hom t (Pi.basisFun k _ (strandVertex I h))
    (strandVertex I (swapAllowed I (commutative_of_crossing I c) h))

private theorem scalar_col (c : (T).Crossing) {x y t : Option S} (h : t ∈ outputs I x y) :
    (c.app (strand x k) (strand y k)).hom t (Pi.basisFun k _ (strandVertex I h)) =
      scalar I c h • Pi.basisFun k _ (strandVertex I (swapAllowed I (commutative_of_crossing I c) h)) := by
  classical
  funext j
  rw [vertex_unique I (swapAllowed I (commutative_of_crossing I c) h) j]
  simp [scalar, Pi.basisFun_apply, Pi.single_apply]

private theorem scalar_ne_zero (c : (T).Crossing) {x y t : Option S} (h : t ∈ outputs I x y) :
    scalar I c h ≠ 0 := by
  classical
  intro hz
  let C := c.app (strand x k) (strand y k)
  let v := Pi.basisFun k _ (strandVertex (k := k) I h)
  have e := congrArg (fun f : familyTensor I (strand x k) (strand y k) ⟶ _ => f t v)
    C.hom_inv_id
  change C.inv t (C.hom t v) = v at e
  have col : C.hom t v = 0 := by erw [scalar_col I c h, hz, zero_smul]
  rw [col, map_zero] at e
  have h0 := congrFun e (strandVertex I h)
  simp [v, Pi.basisFun_apply, Pi.single_apply] at h0

/-- Extract the units on binary vertices from an arbitrary natural crossing. -/
noncomputable def crossingWeights (c : (T).Crossing) : Weights I k :=
  fun _ _ _ h => Units.mk0 (scalar I c h) (scalar_ne_zero I c h)

theorem crossing_column (c : (T).Crossing) {X Y : Fam} {t} (d : FusionCopies I X.index Y.index t) :
    (c.app X Y).hom t (Pi.basisFun k _ d) =
      (crossingWeights I c _ _ _ d.allowed : k) • Pi.basisFun k _ (swapCopy I (commutative_of_crossing I c) d) := by
  obtain ⟨x,y,i,j,h⟩ := d
  have e := congrArg (fun f : familyTensor I (strand x k) (strand y k) ⟶ familyTensor I Y X =>
    f t (Pi.basisFun k _ (strandVertex I h))) (c.natural (inclusion i) (inclusion j))
  change (c.app X Y).hom t (familyTensorMap I (inclusion i) (inclusion j) t _) =
    familyTensorMap I (inclusion j) (inclusion i) t ((c.app _ _).hom t _) at e
  erw [tensor_inclusion, scalar_col I c h, map_smul, tensor_inclusion] at e
  exact e

/-- Extraction and reconstruction for natural crossing isomorphisms, before
the two hexagon tests. -/
noncomputable def crossingEquiv (hc : ∀ s t : S, s*t=t*s) : (T).Crossing ≃ Weights I k where
  toFun := crossingWeights I
  invFun := weightedCrossing I hc
  left_inv c := by
    apply Semigroupal.Crossing.ext
    funext X Y
    apply Iso.ext
    funext t
    apply (Pi.basisFun k _).ext
    exact fun d => (weightedMap_col I hc _ d).trans (crossing_column I c d).symm
  right_inv w := by
    funext x y t h
    apply Units.ext
    change weightedMap I hc w _ _ t (Pi.basisFun k _ (strandVertex I h)) _ = _
    erw [weightedMap_col I hc w (strandVertex I h)]
    classical
    simp [swapCopy, strandVertex, Pi.basisFun_apply, Pi.single_apply]

end TYSemigroups.Diagram.Braiding
