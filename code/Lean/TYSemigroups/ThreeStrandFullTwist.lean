import TYSemigroups.ThreeStrandCrossings

/-! # The three-red full twist (Example 8D.6)

The computation of the example works for every braided TY datum over its
ground field: the half turn is β times the normalized Fourier transform,
and the existence of the braiding forces that transform to be involutive.
-/

namespace TYSemigroups.Diagram.ThreeRedBraid

open Braiding ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1)
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "p" => parametersOfDiagram I χ H c
local notation "b₁" => first I χ c
local notation "b₂" => second I χ c

/-- The square of either three-crossing half twist in the diagram quotient. -/
theorem halfTwist_sq : (b₁ * b₂ * b₁)^2 = ((p).β : k)^2 • 1 := by
  classical
  apply (endThreeEquiv I χ H).injective
  have hF := χ.inverseFourier_eq_fourier (τ := τ) (exponent_two_of_braiding I χ H c)
  have ff : χ.fourier τ * χ.fourier τ = 1 := hF ▸ χ.inverseFourier_mul_fourier H
  rw [map_pow, map_smul, map_one, first_second_first_matrix I χ H c, pow_two,
    Matrix.smul_mul, Matrix.mul_smul, ff, smul_smul, pow_two]

/-- The full positive braid on three red strands acts by the scalar β².
Multiplication in the diagram endomorphism algebra applies the rightmost factor first. -/
theorem fullTwist : (b₁ * b₂)^3 = ((p).β : k)^2 • 1 := by
  classical
  calc
    (b₁ * b₂)^3 = (b₁ * b₂ * b₁) * (b₂ * b₁ * b₂) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (b₁ * b₂ * b₁)^2 := by rw [← braid_relation I χ H c, pow_two]
    _ = _ := halfTwist_sq I χ H c

end TYSemigroups.Diagram.ThreeRedBraid
