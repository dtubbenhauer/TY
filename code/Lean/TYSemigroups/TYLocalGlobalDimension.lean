import TYSemigroups.LocalGlobalDimension
import TYSemigroups.RedPowerTrace

/-! The global dimension in Remark 7D.5 and the characteristic-two example
after Remark 1C.3. The labels index all local simples. Every summand below
uses the scalar of the spherical closure of the actual simple identity. -/

open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)

def localGlobalDimensionScalar (j : LocalPivotalStructure χ H) : k := by
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨H⟩
  letI := additiveMonoidalCategory J χ H
  letI := groupIdealAdditiveRigid χ H
  exact RedPowerTrace.unitScalar χ (∑ t : Option A,
    PivotalTrace.right (j.val.app (B t)) (𝟙 _) ≫ PivotalTrace.right (j.val.app (B t)) (𝟙 _))

/-- Read the scalar of the local-unit endomorphism calculated in Remark 7D.5. -/
theorem localGlobalDimensionScalar_eq (j : LocalPivotalStructure χ H) :
    localGlobalDimensionScalar χ H j = 2*(Fintype.card A : k) := by
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨H⟩
  letI := additiveMonoidalCategory J χ H
  letI := groupIdealAdditiveRigid χ H
  unfold localGlobalDimensionScalar
  rw [localGlobalDimension χ H j, map_smul, RedPowerTrace.unitScalar_id, smul_eq_mul, mul_one]

/-- Vanishing is equivalent to characteristic two, since normalization forces
the group order to be nonzero. -/
theorem localGlobalDimensionScalar_eq_zero_iff (j : LocalPivotalStructure χ H) :
    localGlobalDimensionScalar χ H j = 0 ↔ ringChar k = 2 := by
  have hN : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at H
  rw [localGlobalDimensionScalar_eq, mul_eq_zero, or_iff_left hN]
  rw [← neg_one_eq_one_iff]
  constructor <;> intro h <;> linear_combination -h

/-- Separability under the global-dimension definition of Remark 7D.5. -/
theorem localGlobalDimensionScalar_ne_zero_iff (j : LocalPivotalStructure χ H) :
    localGlobalDimensionScalar χ H j ≠ 0 ↔ ringChar k ≠ 2 :=
  not_congr (localGlobalDimensionScalar_eq_zero_iff χ H j)

end
end TYSemigroups.Diagram.ErasedWord
