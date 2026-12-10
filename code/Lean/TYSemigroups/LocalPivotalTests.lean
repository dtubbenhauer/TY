import TYSemigroups.LocalPivotalClassification
import TYSemigroups.PivotalPartialTrace
import TYSemigroups.PivotalDimensionFusion

/-! Lemma 7F.1 for every pivotal structure of the additive diagram category. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open ThreeRedTrees PivotalTrace
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum J χ (τ := τ)
local notation "F" => includeCoupon χ (τ := τ)
noncomputable local instance testMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance testRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance testMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance testMonLin : MonoidalLinear k C := additiveMonoidalLinear J χ H

variable (j : LocalPivotalStructure χ (τ := τ) hn.out)
local notation "dₘ" => Pivotal.redDimension (localPivotalEquiv χ H j) τ

theorem pivotalTrace_binaryProjector (a : A) :
    right (j.val.app ((F).obj (pos D pair))) ((F).map
      (binaryProjector D a : pos D pair ⟶ pos D pair)) = 𝟙 (𝟙_ C) := by
  rw [right_binaryProjector]
  simpa using (localPivotal_dimensions χ H j (some a)).1

theorem pivotalTrace_matrixUnit [DecidableEq A] (a c : A) :
    right (j.val.app ((F).obj (pos D triple))) ((F).map
      (matrixUnit J χ (τ := τ) a c : pos D triple ⟶ pos D triple)) =
      if a = c then dₘ • 𝟙 (𝟙_ C) else 0 := by
  rw [right_matrixUnit, (localPivotal_dimensions χ H j none).1]
  rfl

/-- Partial categorical trace of the actual fusion followed by splitting on
the right red strand. The remaining strand is simple, and Fubini determines
the coefficient by its full closure. -/
theorem pivotalPartial_channel (o : outputs J none none) :
    rightPartial (j.val.app (B none)) (simpleFusionP J χ none none o ≫ simpleFusionI J χ none none o) =
      dₘ⁻¹ • 𝟙 (B none) := by
  let m := B none
  let p : m ⊗ m ⟶ B o.val := simpleFusionP J χ none none o
  let i : B o.val ⟶ m ⊗ m := simpleFusionI J χ none none o
  let f := p ≫ i
  obtain ⟨z,hz⟩ := simpleEnd_isScalar χ none (rightPartial (j.val.app m) f)
  change rightPartial (j.val.app m) f = _
  rw [hz]
  suffices z = dₘ⁻¹ by rw [this]
  obtain ⟨a, ha⟩ : ∃ a : A, o.val = some a := by
    cases h : o.val with
    | none => have ho := o.property; rw [h] at ho; simp [outputs, FusionRules.simple] at ho
    | some a => exact ⟨a,rfl⟩
  have hb : right (j.val.app (B o.val)) (𝟙 _) = 𝟙 (𝟙_ C) := by
    rw [ha]
    simpa using (localPivotal_dimensions χ H j (some a)).1
  have hc : right (j.val.app (m ⊗ m)) f = 𝟙 (𝟙_ C) := by
    exact (right_cyclic (j.val.app (m ⊗ m)) (j.val.app (B o.val)) p i (j.val.hom.naturality p)).trans
      ((congrArg (right (j.val.app (B o.val))) (simpleFusion_cancel J χ none none o)).trans hb)
  have he := (right_rightPartial j f).trans hc
  rw [hz] at he
  change rightLinear (R := k) (j.val.app m) (z • 𝟙 m) = _ at he
  rw [map_smul] at he
  have hm : rightLinear (R := k) (j.val.app m) (𝟙 m) = dₘ • 𝟙 (𝟙_ C) :=
    (localPivotal_dimensions χ H j none).1
  rw [hm, smul_smul] at he
  exact eq_inv_of_mul_eq_one_left (unit_scalar_faithful χ (τ := τ) (he.trans (one_smul k _).symm))

end TYSemigroups.Diagram.ErasedWord
