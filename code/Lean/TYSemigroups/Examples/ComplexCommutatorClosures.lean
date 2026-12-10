import TYSemigroups.Examples.ComplexCyclicData
import TYSemigroups.RedCommutator
import TYSemigroups.RedPowerClosure

/-! # The complex commutators of Example 7G.5

The first coupon is (6B.8), read from the bottom strand boundary to the top:
apply `X²`, `Z²`, `X`, then `Z`. In particular `X` carries the inverse
generator at site two. The order-four example uses the generator at both
sites. The closures below use the positive pivotal structure for either τ.
-/

open CategoryTheory
namespace TYSemigroups.Examples.ComplexCyclic
open Diagram Diagram.RedSites Diagram.RedPowerTrace
noncomputable section

section Three
variable {τ : ℂ} [h : Fact ((Fintype.card C₃ : ℂ) * τ ^ 2 = 1)]
local notation "J" => GroupIdeal.whole C₃
local notation "D" => globalRelations J χ₃ τ
local notation "Z" => u D χ₃ 1 0 g₃
local notation "X" => u D χ₃ 1 1 (g₃ ^ 2)

/-- The four coupons of (6B.8), with their printed powers and site labels. -/
def cubicCommutator (τ : ℂ) : B (globalRelations J χ₃ τ) 1 :=
  let clock := u (globalRelations J χ₃ τ) χ₃ 1 0 g₃
  let shift := u (globalRelations J χ₃ τ) χ₃ 1 1 (g₃ ^ 2)
  clock * shift * clock ^ 2 * shift ^ 2

include h in
theorem cubic_weyl : Z * X = ζ • (X * Z) := by
  have hg : g₃ ^ 2 = g₃⁻¹ := by decide
  have he : (χ₃.value g₃ (g₃ ^ 2))⁻¹ = ζ := by
    rw [hg, χ₃.value_symm, χ₃.value_inv_left, inv_inv, χ₃_generator]
  rw [← he]
  exact u_adjacent J χ₃ h.out 1 0 1 rfl g₃ (g₃ ^ 2)

include h in
/-- Diagrammatic reduction before closing the boundary. -/
theorem cubicCommutator_eq : cubicCommutator τ = ζ • (1 : B D 1) := by
  have order (i : Fin 2) (a : C₃) (ha : a * (a * a) = 1) :
      u D χ₃ 1 i a * (u D χ₃ 1 i a) ^ 2 = 1 := by
    rw [sq, u_mul, u_mul, ha, u_one]
  rw [cubicCommutator, cubic_weyl, smul_mul_assoc, smul_mul_assoc,
    mul_assoc X Z, order 0 g₃ (by decide), mul_one, order 1 (g₃^2) (by decide)]

theorem cubicCommutator_normalized (ρ : Pivotal.Sign ℂ) :
    normalized J χ₃ ρ 3 (by decide) (cubicCommutator τ) = ζ := by
  rw [cubicCommutator_eq, map_smul, normalized_one, smul_eq_mul, mul_one]

theorem cubicCommutator_scalar :
    scalar J χ₃ (Pivotal.positiveSign h.out) (Word.redPower 3 (by decide))
      (cubicCommutator τ) = 3 * (Real.sqrt 3 : ℂ) * ζ := by
  rw [cubicCommutator_eq, map_smul, scalar_one_power, Pivotal.redDimension_positiveSign,
    card₃, smul_eq_mul]
  push_cast
  linear_combination ζ * (Real.sqrt 3 : ℂ) * sqrt₃_sq

theorem cubicCommutator_closure :
    ambientClosure J χ₃ (Pivotal.positiveSign h.out) 3 (by decide) (cubicCommutator τ) =
      (3 * (Real.sqrt 3 : ℂ) * ζ) • 𝟙 (IdealRelabelling.closureBoundary J χ₃ (τ := τ)) := by
  rw [ambientClosure_eq_scalar, cubicCommutator_scalar]

end Three

section Four
variable {τ : ℂ} [h : Fact ((Fintype.card C₄ : ℂ) * τ ^ 2 = 1)]
local notation "J" => GroupIdeal.whole C₄
local notation "D" => globalRelations J χ₄ τ
local notation "s" => fourierUnit D χ₄ 1 0 g₄
local notation "t" => fourierUnit D χ₄ 1 1 g₄

/-- The two unit diagrams at the residue `1` of the additively written C₄. -/
def quarticCommutator (τ : ℂ) : B (globalRelations J χ₄ τ) 1 :=
  let first := fourierUnit (globalRelations J χ₄ τ) χ₄ 1 0 g₄
  let second := fourierUnit (globalRelations J χ₄ τ) χ₄ 1 1 g₄
  ↑(first * second * first⁻¹ * second⁻¹)

include h in
theorem quartic_weyl : (s : B D 1) * t = (-Complex.I) • ((t : B D 1) * s) := by
  simpa only [χ₄_generator, Complex.inv_I] using u_adjacent J χ₄ h.out 1 0 1 rfl g₄ g₄

include h in
theorem quarticCommutator_eq : quarticCommutator τ = (-Complex.I) • (1 : B D 1) := by
  simpa only [quarticCommutator, χ₄_generator, Complex.inv_I] using
    adjacent_commutator J χ₄ h.out 1 0 1 rfl g₄ g₄

theorem quarticCommutator_normalized (ρ : Pivotal.Sign ℂ) :
    normalized J χ₄ ρ 3 (by decide) (quarticCommutator τ) = -Complex.I := by
  rw [quarticCommutator_eq, map_smul, normalized_one, smul_eq_mul, mul_one]

theorem quarticCommutator_scalar :
    scalar J χ₄ (Pivotal.positiveSign h.out) (Word.redPower 3 (by decide))
      (quarticCommutator τ) = -8 * Complex.I := by
  rw [quarticCommutator_eq, map_smul, scalar_one_power, Pivotal.redDimension_positiveSign,
    card₄, smul_eq_mul]
  have hFour : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hFour]
  ring

theorem quarticCommutator_closure :
    ambientClosure J χ₄ (Pivotal.positiveSign h.out) 3 (by decide) (quarticCommutator τ) =
      (-8 * Complex.I) • 𝟙 (IdealRelabelling.closureBoundary J χ₄ (τ := τ)) := by
  rw [ambientClosure_eq_scalar, quarticCommutator_scalar]

end Four
end
end TYSemigroups.Examples.ComplexCyclic
