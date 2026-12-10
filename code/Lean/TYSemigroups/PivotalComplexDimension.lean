import TYSemigroups.PivotalSigns
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! The scalar of the pivotal red loop and the positive choice in (7D.2). -/

namespace TYSemigroups.Pivotal

section Field
variable {k : Type*} [Field k]

/-- The scalar of the red loop, with the sign from the red pivotal component. -/
def redDimension (ρ : Sign k) (τ : k) : k := (ρ.val : k) * τ⁻¹

/-- Squaring the pivotal red dimension removes its sign in all characteristics. -/
theorem redDimension_sq {N : ℕ} {τ : k} (hτ : (N : k) * τ ^ 2 = 1)
    (ρ : Sign k) : redDimension ρ τ ^ 2 = N := by
  rw [redDimension, mul_pow, val_sq, one_mul, inv_pow]
  exact inv_eq_of_mul_eq_one_left hτ

end Field

section Complex
variable {N : ℕ} {τ : ℂ}

private theorem sqrtCard_sq (N : ℕ) : (↑(Real.sqrt (N : ℝ)) : ℂ) ^ 2 = (N : ℂ) := by
  norm_cast
  exact Real.sq_sqrt (Nat.cast_nonneg N)

/-- The sign ν=τ√N is a square root of unity for either normalization of τ. -/
noncomputable def positiveSign (hτ : (N : ℂ) * τ ^ 2 = 1) : Sign ℂ := by
  let z : ℂ := τ * ↑(Real.sqrt (N : ℝ))
  have hs : z ^ 2 = 1 := by rw [show z^2 = τ^2 * _ by exact mul_pow .., sqrtCard_sq, mul_comm, hτ]
  exact ⟨⟨z, z, by simpa only [sq] using hs, by simpa only [sq] using hs⟩, Units.ext hs⟩

/-- The red dimension in the positive structure is the real square root of N. -/
theorem redDimension_positiveSign (hτ : (N : ℂ) * τ ^ 2 = 1) :
    redDimension (positiveSign hτ) τ = ↑(Real.sqrt (N : ℝ)) := by
  have ht : τ ≠ 0 := by intro h; simp [h] at hτ
  change (τ * _) * τ⁻¹ = _
  field_simp

/-- Positivity singles out exactly ν. The imaginary part vanishes for either sign. -/
theorem redDimension_positive_iff (hτ : (N : ℂ) * τ ^ 2 = 1) (ρ : Sign ℂ) :
    (0 < (redDimension ρ τ).re ∧ (redDimension ρ τ).im = 0) ↔ ρ = positiveSign hτ := by
  have hN : N ≠ 0 := by intro h; simp [h] at hτ
  have hpos : 0 < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  constructor
  · intro hp
    have hs := redDimension_sq hτ ρ
    rw [← sqrtCard_sq N, sq_eq_sq_iff_eq_or_eq_neg] at hs
    rcases hs with h | h
    · apply Subtype.ext
      apply Units.ext
      have ht : τ ≠ 0 := by intro h; simp [h] at hτ
      have H := congrArg (fun z : ℂ => z * τ) h
      simpa only [redDimension, mul_assoc, inv_mul_cancel₀ ht, mul_one, positiveSign, mul_comm τ] using H
    · rw [h, Complex.neg_re, Complex.ofReal_re] at hp
      exact (not_lt_of_ge (le_of_lt hpos) (neg_pos.mp hp.1)).elim
  · rintro rfl
    rw [redDimension_positiveSign]
    exact ⟨hpos, rfl⟩

end Complex
end TYSemigroups.Pivotal
