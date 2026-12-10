import TYSemigroups.BraidingGauss
import Mathlib.Analysis.Complex.Basic

/-! The sign of the bicharacter in §8A and the complex form of Lemma 8B.4. -/
namespace TYSemigroups.TYBicharacter
variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)

theorem pairing_sign (ha : ∀ a : A, a*a=1) (a b : A) :
    χ.value a b = 1 ∨ χ.value a b = -1 :=
  mul_self_eq_one_iff.mp <| (congrArg (fun z => z * χ.value a b)
    (value_self_inverse (χ := χ) ha a b)).symm.trans (inv_mul_cancel₀ (χ.pairing a b).ne_zero)

theorem fourier_eq_inverse (ha : ∀ a : A, a*a=1) (τ : k) :
    χ.fourier τ = χ.inverseFourier τ := by
  ext b a
  rw [χ.fourier_apply, value_self_inverse ha, χ.value_symm]
  rfl

/-- Over ℂ the inverse fourth roots are complex conjugates. -/
theorem Refinement.norm_gauss_sq [Fintype A] {χ : TYBicharacter A ℂ} (q : χ.Refinement)
    (ha : ∀ a : A, a*a=1) : ‖q.gauss‖^2 = (Fintype.card A : ℝ) := by
  have inv (a : A) : (q.q a : ℂ)⁻¹ = (starRingEnd ℂ) (q.q a : ℂ) :=
    Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (by
      exact congrArg (fun u : ℂˣ => (u : ℂ)) (q.q_pow_four ha a)) (by decide : 4 ≠ 0))
  have h := q.gauss_product
  simp_rw [inv] at h
  rw [← map_sum] at h
  change (starRingEnd ℂ) q.gauss * q.gauss = _ at h
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

end TYSemigroups.TYBicharacter
