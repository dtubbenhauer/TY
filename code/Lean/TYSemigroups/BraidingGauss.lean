import TYSemigroups.LocalFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Quadratic refinements, the two Gauss sums, and the normalized Fourier
hexagon in the fixed tree coordinates of §8B. -/
namespace TYSemigroups
namespace TYBicharacter

variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)

/-- Equation (8B.2), with values in the units of the ground field. -/
@[ext] structure Refinement where
  q : A → kˣ
  twist : ∀ a b, q (a*b) = q a * q b * χ.pairing a b

variable {χ} (Q : χ.Refinement)

@[simp] theorem Refinement.q_one : Q.q 1 = 1 := by
  simpa using (mul_left_cancel (a := Q.q 1) (b := 1) (c := Q.q 1)
    (by simpa using Q.twist 1 1)).symm

theorem pairing_self_inverse (h : ∀ a : A, a*a=1) (a b : A) :
    (χ.pairing a b)⁻¹ = χ.pairing a b := by
  apply inv_eq_of_mul_eq_one_right
  change χ.pairing a b * χ.pairing a b = 1
  rw [← MonoidHom.mul_apply, ← map_mul, h, map_one, MonoidHom.one_apply]

theorem value_self_inverse (h : ∀ a : A, a*a=1) (a b : A) :
    (χ.value a b)⁻¹ = χ.value a b := by
  simpa [value] using congrArg Units.val (pairing_self_inverse (χ := χ) h a b)

theorem Refinement.q_sq (h : ∀ a : A, a*a=1) (a : A) : Q.q a ^ 2 = χ.pairing a a := by
  have H := Q.twist a a
  rw [h, Q.q_one] at H
  calc
    _ = (χ.pairing a a)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_two] using H.symm)
    _ = _ := pairing_self_inverse h a a

theorem Refinement.q_pow_four (h : ∀ a : A, a*a=1) (a : A) : Q.q a ^ 4 = 1 := by
  rw [show 4 = 2*2 by decide, pow_mul, Q.q_sq h, pow_two]
  calc χ.pairing a a * χ.pairing a a = (χ.pairing a a)⁻¹ * χ.pairing a a := by rw [pairing_self_inverse h]
       _ = 1 := inv_mul_cancel _

variable [Fintype A]

/-- The Gauss sum over the actual ground field, including positive characteristic. -/
def Refinement.gauss : k := ∑ b, (Q.q b : k)

theorem Refinement.gauss_shift (a : A) :
    ∑ b, (Q.q b : k) * χ.value a b = Q.gauss / (Q.q a : k) := by
  apply (eq_div_iff (Q.q a).ne_zero).2
  rw [Finset.sum_mul]
  calc
    _ = ∑ b, (Q.q (a*b) : k) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Q.twist, Units.val_mul, Units.val_mul]
      change _ = _ * _ * χ.value a b
      ring
    _ = _ := (Group.mulLeft_bijective a).sum_comp (fun b => (Q.q b : k))

theorem Refinement.gauss_product :
    (∑ b, (↑(Q.q b) : k)⁻¹) * Q.gauss = (Fintype.card A : k) := by
  classical
  calc
    _ = ∑ a, ∑ b, (Q.q b : k) * χ.value a b := by
      simp only [Q.gauss_shift, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro _ _
      exact mul_comm _ _
    _ = ∑ b, (Q.q b : k) * ∑ a, χ.value b a := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [χ.value_symm]
    _ = _ := by simp [χ.character_sum, mul_ite]

/-- The parameters of (8B.2)–(8B.3). No square roots are presumed to exist. -/
@[ext] structure BraidingParameters (χ : TYBicharacter A k) (τ : k) extends χ.Refinement where
  β : kˣ
  beta_sq : (β : k)^2 = τ * toRefinement.gauss

theorem Refinement.gauss_ne_zero {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1) :
    Q.gauss ≠ 0 := by
  intro H
  have h := Q.gauss_product
  rw [H, mul_zero] at h
  simp [← h] at hτ

/-- The first three-red hexagon on the existing Fourier matrix is equivalent
to just the scalar equation on β. Row and column use the fixed tree convention. -/
theorem Refinement.fourier_hexagon_iff [DecidableEq A] (h : ∀ a : A, a*a=1)
    {τ : k} (hτ : τ ≠ 0) (β : kˣ) :
    χ.fourier τ * Matrix.diagonal (fun a => (Q.q a : k)) * χ.fourier τ =
      Matrix.diagonal (fun a => (β : k)/(Q.q a : k)) * χ.fourier τ *
        Matrix.diagonal (fun a => (β : k)/(Q.q a : k)) ↔
      (β : k)^2 = τ * Q.gauss := by
  have entry (a c : A) :
      (χ.fourier τ * Matrix.diagonal (fun b => (Q.q b : k)) * χ.fourier τ) a c =
        τ^2 * (Q.gauss / (Q.q (a*c) : k)) := by
    rw [Matrix.mul_apply, ← Q.gauss_shift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.mul_diagonal, χ.fourier_apply, χ.fourier_apply, value_self_inverse h,
      value_self_inverse h, χ.value_mul_left, χ.value_symm b a]
    ring
  have rhs (a c : A) :
      (Matrix.diagonal (fun b => (β : k)/(Q.q b : k)) * χ.fourier τ *
        Matrix.diagonal (fun b => (β : k)/(Q.q b : k))) a c =
        (β : k)/(Q.q a : k) * (τ * χ.value a c) * ((β : k)/(Q.q c : k)) := by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, χ.fourier_apply,
      value_self_inverse h, χ.value_symm]
  constructor
  · intro eq
    have H := congrFun (congrFun eq 1) 1
    rw [entry, rhs] at H
    simp [pow_two] at H
    apply mul_left_cancel₀ hτ
    linear_combination -H
  · intro H
    ext a c
    rw [entry, rhs, Q.twist, Units.val_mul, Units.val_mul]
    change τ^2 * (Q.gauss / (_ * _ * χ.value a c)) = _
    rw [div_eq_mul_inv, mul_inv_rev, value_self_inverse h]
    field_simp
    linear_combination (τ * χ.value a c) * (-H)

end TYBicharacter
end TYSemigroups
