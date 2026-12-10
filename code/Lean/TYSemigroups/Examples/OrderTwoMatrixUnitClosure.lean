import TYSemigroups.PositivePivotalTrace
import TYSemigroups.LocalPivotalTests
import TYSemigroups.ComplexOrderTwoData
import TYSemigroups.ThreeRedEvaluation
import TYSemigroups.WholeGroupIdeal

/-! The pivotal closure of the order-two three-red matrix units in Example 7F.2. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.ComplexOrderTwo
open Diagram Diagram.ErasedWord Diagram.ThreeRedTrees
noncomputable section

variable {τ : ℂ} [h : Fact ((Fintype.card C₂ : ℂ) * τ ^ 2 = 1)]
local notation "J" => GroupIdeal.whole C₂
local notation "D" => globalRelations J bicharacter τ
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "F" => includeCoupon bicharacter (τ := τ)
local instance matrixUnitClosureMonoidalCategory : MonoidalCategory C := additiveMonoidalCategory J bicharacter h.out
local instance matrixUnitClosureRigidCategory : RigidCategory C := groupIdealAdditiveRigid bicharacter h.out

/-- Include the actual three-strand diagram in the additive category, then
close using the canonical pivot. The two drawn coupons specialize to
`a = g, c = 1` and `a = c = 1`. -/
theorem positive_matrixUnit_closure (a c : C₂) :
    PivotalTrace.right ((positivePivotal bicharacter (τ := τ)).val.app ((F).obj (pos D triple)))
      ((F).map (matrixUnit J bicharacter (τ := τ) a c : pos D triple ⟶ pos D triple)) =
      if a = c then sqrtTwo • 𝟙 (𝟙_ C) else 0 := by
  have hcard : Fintype.card C₂ = 2 := rfl
  simpa only [positivePivotal, Equiv.apply_symm_apply, Pivotal.redDimension_positiveSign, hcard,
    Nat.cast_ofNat, sqrtTwo] using
    pivotalTrace_matrixUnit bicharacter (positivePivotal bicharacter (τ := τ)) a c

/-- The nonzero off-diagonal diagram in the drawing has zero square. -/
theorem offDiagonal_nilpotent :
    matrixUnit J bicharacter (τ := τ) g 1 ≠ 0 ∧
      compQ D (matrixUnit J bicharacter (τ := τ) g 1)
        (matrixUnit J bicharacter (τ := τ) g 1) = 0 := by
  constructor
  · exact (matrixUnits_independent J bicharacter h.out).ne_zero (g, 1)
  · rw [matrixUnit_comp, if_neg g_ne_one]

end
end TYSemigroups.ComplexOrderTwo
