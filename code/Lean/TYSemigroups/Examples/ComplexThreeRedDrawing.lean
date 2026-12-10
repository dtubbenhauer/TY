import TYSemigroups.Examples.ComplexCyclicData
import TYSemigroups.ThreeRedEvaluation
import TYSemigroups.WholeGroupIdeal

/-!
# Example 6A.9 over the complex numbers

Read the drawings from bottom to top. In 6A.9 the lower, middle, and upper
channels are `1`, `g`, and `g`, so the coefficient of the tree pair with row
`g` and column `1` is `ζ / 3`. In 6B.7 the middle channel is `1` and the
coefficient is `1 / 3`. Use `example6A9_as_printed` and `example6B7_as_printed`
for these drawings. The older theorem names below preserve the r16 API.
-/

namespace TYSemigroups.Examples.ComplexCyclic

open Diagram Diagram.ThreeRedTrees

variable (ν : ℂ) (hν : ν ^ 2 = 1)
include hν

local notation "J" => GroupIdeal.whole C₃
local notation "D" => globalRelations J χ₃ (τ₃ ν)
local notation "L" => leftProjector J χ₃ (τ := τ₃ ν)
local notation "R" => rightProjector J χ₃ (τ := τ₃ ν)
local notation "M" => matrixUnit J χ₃ (τ := τ₃ ν)

/-- The opposite orientation to the drawing in 6A.9: source `g`, target `1`. -/
theorem drawnSandwich_complex :
    compQ D (L g₃) (compQ D (R g₃) (L 1)) = (ζ⁻¹ / 3) • M 1 g₃ := by
  rw [triple_projector J χ₃ (norm₃ ν hν), one_mul, χ₃.value_inv_left,
    χ₃_generator, card₃]
  norm_num

/-- The orientation printed in 6A.9: source `1`, target `g`. -/
theorem reversedSandwich_complex :
    compQ D (L 1) (compQ D (R g₃) (L g₃)) = (ζ / 3) • M g₃ 1 := by
  rw [triple_projector J χ₃ (norm₃ ν hν), inv_one, mul_one, χ₃_generator, card₃]
  norm_num

/-- The all-`g` sandwich in the second drawing of Example 6A.9. -/
theorem diagonalSandwich_complex :
    compQ D (L g₃) (compQ D (R g₃) (L g₃)) = (1 / 3 : ℂ) • L g₃ := by
  rw [repeated_projector J χ₃ (norm₃ ν hν), card₃]
  norm_num

/-- On the opposite orientation, the `(1,g)` coordinate distinguishes the
coefficient from the one on the printed diagram, for either TY sign. -/
theorem drawnSandwich_ne_printed_complex :
    compQ D (L g₃) (compQ D (R g₃) (L 1)) ≠ (ζ / 3) • M 1 g₃ := by
  rw [drawnSandwich_complex ν hν]
  intro he
  have hc := congrArg (fun f => evaluateMatrix J χ₃ (norm₃ ν hν) f 1 g₃) he
  simp only [map_smul, evaluate_matrixUnit, Matrix.smul_apply, Matrix.stdBasisMatrix,
    Matrix.of_apply, and_self, if_true, smul_eq_mul, mul_one] at hc
  have hi : ζ⁻¹ = ζ := (div_left_inj' (by norm_num : (3 : ℂ) ≠ 0)).mp hc
  have hz := ζ_primitive.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
  apply hz
  calc
    ζ ^ 2 = ζ⁻¹ * ζ := by rw [pow_two, hi]
    _ = 1 := inv_mul_cancel₀ (ζ_primitive.ne_zero (by decide))

/-- The transpose of the first inset of Example 6B.7, with source `g`,
target `1`, and identity middle channel. Its coefficient is `τ² = 1/3`. -/
theorem unitMiddle_sandwich_complex :
    compQ D (L g₃) (compQ D (R 1) (L 1)) = (τ₃ ν)^2 • M 1 g₃ ∧
    (τ₃ ν)^2 • M 1 g₃ = (1 / 3 : ℂ) • M 1 g₃ := by
  have h := norm₃ ν hν
  rw [card₃] at h
  norm_num at h
  have hs : (τ₃ ν)^2 = 1/3 := by linear_combination h / 3
  rw [triple_projector J χ₃ (norm₃ ν hν), χ₃.value_symm _ 1, χ₃.value_one_left, card₃, hs]
  norm_num

omit hν in
/-- The second inset composes opposite off-diagonal tree pairs and gives `L₁`. -/
theorem unitMiddle_contraction_complex : compQ D (M g₃ 1) (M 1 g₃) = L 1 := by
  rw [matrixUnit_comp, if_pos rfl]
  rfl

/-- Example 6A.9, first drawing, from the lower channel `1` to the upper channel `g`. -/
theorem example6A9_as_printed :
    compQ D (L 1) (compQ D (R g₃) (L g₃)) = (ζ / 3) • M g₃ 1 :=
  reversedSandwich_complex ν hν

/-- Example 6B.7, first inset, with the identity middle channel and the same outer channels. -/
theorem example6B7_as_printed :
    compQ D (L 1) (compQ D (R 1) (L g₃)) = (1 / 3 : ℂ) • M g₃ 1 := by
  rw [triple_projector J χ₃ (norm₃ ν hν), inv_one, mul_one,
    χ₃.value_symm g₃ 1, χ₃.value_one_left, card₃]
  norm_num

end TYSemigroups.Examples.ComplexCyclic
