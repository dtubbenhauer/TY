import TYSemigroups.TreeBasisEquivalence

/-! The ambient unit obstruction of Proposition 7A.1 for the finite additive
completion of the positive-word diagram category. -/

open CategoryTheory

namespace TYSemigroups.Diagram

universe u v

variable {S : Type u} {A k : Type*} [Group A] [Semigroup S] [Field k]
  [Fintype A] [Fintype S] (I : GroupIdeal A S)

/-- A graded simple with one copy in the indicated degree. -/
private noncomputable def testStrand (t : Option S) (k : Type*) [Field k] :
    ChannelFamily.{u} (Option S) k := by
  classical
  exact ⟨fun r => ULift.{u} (PLift (r = t))⟩

/-- A graded isomorphism preserves the dimension of every individual block. -/
theorem card_index_of_channelIso {L : Type*} {X Y : ChannelFamily.{v} L k}
    (f : X ≅ Y) (r : L) : Fintype.card (X.index r) = Fintype.card (Y.index r) := by
  let g : (X.index r → k) ≃ₗ[k] (Y.index r → k) :=
    LinearEquiv.ofLinear (f.hom r) (f.inv r)
      (congrFun f.inv_hom_id r) (congrFun f.hom_inv_id r)
  rw [← Module.finrank_eq_card_basis (Pi.basisFun k (X.index r)),
    ← Module.finrank_eq_card_basis (Pi.basisFun k (Y.index r))]
  exact g.finrank_eq

private theorem nonempty_index_of_iso {L : Type*} {X Y : ChannelFamily.{v} L k}
    (f : X ≅ Y) (r : L) (h : Nonempty (X.index r)) : Nonempty (Y.index r) := by
  exact Fintype.card_pos_iff.mp
    ((card_index_of_channelIso f r) ▸ Fintype.card_pos_iff.mpr h)

omit [Semigroup S] [Fintype S] in
private theorem testStrand_eq {s r : Option S}
    (h : Nonempty ((testStrand s k).index r)) : r = s := h.some.down.down

/-- In the graded tensor category an arbitrary unit object has a black
constituent which is a two-sided identity of the semigroup. Only the
objectwise isomorphisms are needed. -/
theorem twoSidedIdentity_of_familyTensorUnit (U : ChannelFamily.{u} (Option S) k)
    (left : ∀ X : ChannelFamily.{u} (Option S) k, Nonempty (familyTensor I U X ≅ X))
    (right : ∀ X : ChannelFamily.{u} (Option S) k, Nonempty (familyTensor I X U ≅ X)) :
    ∃ e : S, ∀ s : S, e * s = s ∧ s * e = s := by
  classical
  let M := testStrand (S := S) none k
  have red : Nonempty (M.index none) := ⟨⟨⟨rfl⟩⟩⟩
  have h : Nonempty ((familyTensor I U M).index none) :=
    nonempty_index_of_iso (X := M) (Y := familyTensor I U M) (left M).some.symm none red
  obtain ⟨⟨x,y,i,j,hxy⟩⟩ := h
  have hy := testStrand_eq (k := k) ⟨j⟩
  subst y
  cases x with
  | none => simp [outputs, FusionRules.simple] at hxy
  | some e =>
    refine ⟨e, fun s => ?_⟩
    let X := testStrand (some s) k
    let strand : X.index (some s) := ⟨⟨rfl⟩⟩
    have l : Nonempty ((familyTensor I U X).index (some (e * s))) :=
      ⟨⟨some e,some s,i,strand,by simp [outputs, FusionRules.simple]⟩⟩
    have r : Nonempty ((familyTensor I X U).index (some (s * e))) :=
      ⟨⟨some s,some e,strand,i,by simp [outputs, FusionRules.simple]⟩⟩
    exact ⟨Option.some.inj (testStrand_eq (nonempty_index_of_iso (left X).some _ l)),
      Option.some.inj (testStrand_eq (nonempty_index_of_iso (right X).some _ r))⟩

section Additive

variable {A : Type*} [CommGroup A] [Fintype A] (I : GroupIdeal A S)
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ

include hτ

/-- Transport two objectwise unit laws through the strong semigroupal
evaluation of Theorem 5D.3. The candidate unit is any finite formal sum of
nonempty words in the presented diagram category. -/
theorem twoSidedIdentity_of_additiveTensorUnit (U : Mat_ (Object D))
    (left : ∀ X, Nonempty ((additiveSemigroupal D).tensor U X ≅ X))
    (right : ∀ X, Nonempty ((additiveSemigroupal D).tensor X U ≅ X)) :
    ∃ e : S, ∀ s : S, e * s = s ∧ s * e = s := by
  let E := treeBasisSemigroupalEquivalence I χ hτ
  let F := E.underlying.functor
  let Q := channelSemigroupal I χ hτ
  have tensorCongr {W W' V V' : ChannelFamily.{u} (Option S) k}
      (a : W ≅ W') (b : V ≅ V') : Q.tensor W V ≅ Q.tensor W' V' := {
    hom := Q.tensorMap a.hom b.hom
    inv := Q.tensorMap a.inv b.inv
    hom_inv_id := by rw [← Q.tensor_comp]; simp [Q.tensor_id]
    inv_hom_id := by rw [← Q.tensor_comp]; simp [Q.tensor_id] }
  apply twoSidedIdentity_of_familyTensorUnit I (F.obj U)
  · intro Y
    let X := E.underlying.inverse.obj Y
    let c : F.obj X ≅ Y := E.underlying.counitIso.app Y
    exact ⟨tensorCongr (Iso.refl (F.obj U)) c.symm ≪≫
      E.comparison.μ U X ≪≫ F.mapIso (left X).some ≪≫ c⟩
  · intro Y
    let X := E.underlying.inverse.obj Y
    let c : F.obj X ≅ Y := E.underlying.counitIso.app Y
    exact ⟨tensorCongr c.symm (Iso.refl (F.obj U)) ≪≫
      E.comparison.μ X U ≪≫ F.mapIso (right X).some ≪≫ c⟩

/-- Even before adjoining sums, a two-sided unit on the positive words would
force a two-sided identity of S. Its unit isomorphisms extend to each
summand separately. -/
theorem twoSidedIdentity_of_wordTensorUnit (U : Object D)
    (left : ∀ X, Nonempty ((wordSemigroupal D).tensor U X ≅ X))
    (right : ∀ X, Nonempty ((wordSemigroupal D).tensor X U ≅ X)) :
    ∃ e : S, ∀ s : S, e * s = s ∧ s * e = s := by
  apply twoSidedIdentity_of_additiveTensorUnit I χ hτ ((Mat_.embedding (Object D)).obj U)
  · intro M
    exact ⟨permuteIso (Equiv.punitProd M.ι) (fun i => (left (M.X i.2)).some)⟩
  · intro M
    exact ⟨permuteIso (Equiv.prodPUnit M.ι) (fun i => (right (M.X i.1)).some)⟩

end Additive

end TYSemigroups.Diagram
