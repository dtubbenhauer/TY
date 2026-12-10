import TYSemigroups.AmbientRigidityCriterion
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! Rigidity on the two sides of the equivalence of Theorem 5D.3. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- For the explicit §5A associator, rigidity of the target is equivalent to
rigidity of the additive, unit-erased diagram category. -/
theorem familyRigid_iff_diagramRigid :
    letI := familyMonoidalCategory I χ hτ
    letI := additiveMonoidalCategory I χ hτ
    Nonempty (RigidCategory (ChannelFamily.{u} (Option S) k)) ↔
      Nonempty (RigidCategory (Mat_ (Object D))) := by
  letI := familyMonoidalCategory I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  let E := evaluationEquivalence I χ τ hτ
  letI := additiveEvaluationMonoidal I χ hτ
  letI := E.inverseMonoidal
  constructor
  · rintro ⟨c⟩
    exact ⟨rigidCategoryOfEquivalence E.toAdjunction⟩
  · rintro ⟨c⟩
    exact ⟨rigidCategoryOfEquivalence E.symm.toAdjunction⟩

/-- Proposition 7A.1 on the target category of §5A with its specified fusion tensor. -/
theorem familyRigid_iff_full :
    letI := familyMonoidalCategory I χ hτ
    Nonempty (RigidCategory (ChannelFamily.{u} (Option S) k)) ↔ Function.Surjective I.incl :=
  (familyRigid_iff_diagramRigid I χ hτ).trans (ambientRigid_iff I χ hτ)

end TYSemigroups.Diagram.ErasedWord
