import TYSemigroups.TYCyclicRoots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The complex cyclic data of Examples 4E.5–6, in the paper's generator order. -/
namespace TYSemigroups.Examples.ComplexCyclic
noncomputable section

open TYBicharacter.Cyclic

abbrev C₃ := Multiplicative (ZMod 3)
abbrev C₄ := Multiplicative (ZMod 4)
abbrev g₃ : C₃ := generator 3
abbrev g₄ : C₄ := generator 4

def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem ζ_primitive : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
theorem ζ_cube : ζ ^ 3 = 1 := ζ_primitive.pow_eq_one

theorem ζ_inv : ζ⁻¹ = ζ ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [← pow_succ'] using ζ_cube

theorem I_primitive : IsPrimitiveRoot Complex.I 4 := by
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (4:ℕ)) = Complex.I := by
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  rw [← he]
  exact Complex.isPrimitiveRoot_exp 4 (by decide)

def χ₃ : TYBicharacter C₃ ℂ := unitParameters ζ ζ_primitive 1
def χ₄ : TYBicharacter C₄ ℂ := unitParameters Complex.I I_primitive 1

theorem χ₃_powers (j k : ℕ) : χ₃.value (g₃ ^ j) (g₃ ^ k) = ζ ^ (j*k) := by
  simpa [χ₃, show (1 : ZMod 3).val = 1 by rfl] using unitParameters_value ζ ζ_primitive 1 j k

theorem χ₄_powers (j k : ℕ) : χ₄.value (g₄ ^ j) (g₄ ^ k) = Complex.I ^ (j*k) := by
  simpa [χ₄, show (1 : ZMod 4).val = 1 by rfl] using unitParameters_value Complex.I I_primitive 1 j k

theorem χ₃_generator : χ₃.value g₃ g₃ = ζ := by simpa using χ₃_powers 1 1
theorem χ₄_generator : χ₄.value g₄ g₄ = Complex.I := by simpa using χ₄_powers 1 1

def τ₃ (ν : ℂ) : ℂ := ν / (Real.sqrt 3 : ℂ)
def τ₄ (ν : ℂ) : ℂ := ν / 2

theorem sqrt₃_sq : (Real.sqrt 3 : ℂ)^2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem card₃ : Fintype.card C₃ = 3 := rfl
theorem card₄ : Fintype.card C₄ = 4 := rfl

theorem norm₃ (ν : ℂ) (hν : ν^2 = 1) : (Fintype.card C₃ : ℂ) * (τ₃ ν)^2 = 1 := by
  change (3 : ℂ) * (ν / (Real.sqrt 3 : ℂ)) ^ 2 = 1
  rw [div_pow, hν, sqrt₃_sq]
  norm_num

theorem norm₄ (ν : ℂ) (hν : ν^2 = 1) : (Fintype.card C₄ : ℂ) * (τ₄ ν)^2 = 1 := by
  change (4 : ℂ) * (ν / 2) ^ 2 = 1
  rw [div_pow, hν]
  norm_num

end
end TYSemigroups.Examples.ComplexCyclic
