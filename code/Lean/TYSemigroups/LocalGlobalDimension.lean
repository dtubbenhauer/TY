import TYSemigroups.LocalPivotalClassification

/-! # Global dimension of the local category (Remark 7D.5)

We square and sum the actual closures of the simple identities in the
endomorphism ring of the local tensor unit. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open PivotalTrace
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)

theorem localGlobalDimension (j : LocalPivotalStructure χ H) :
    letI := additiveMonoidalCategory J χ H
    letI := groupIdealAdditiveRigid χ H
    (∑ t : Option A, (right (j.val.app (B t)) (𝟙 _)) ≫
      (right (j.val.app (B t)) (𝟙 _))) =
      (2 * (Fintype.card A : k)) • 𝟙 (𝟙_ C) := by
  letI := additiveMonoidalCategory J χ H
  letI := groupIdealAdditiveRigid χ H
  classical
  rw [Fintype.sum_option]
  simp only [(localPivotal_dimensions χ H j _).1, Option.isNone_none, Option.isNone_some,
    if_true, Bool.false_eq_true, if_false, one_smul,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← sq,
    Pivotal.redDimension_sq H]
  simp [two_mul, add_smul, Nat.cast_smul_eq_nsmul]

end TYSemigroups.Diagram.ErasedWord
