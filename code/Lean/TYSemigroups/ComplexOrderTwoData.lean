import TYSemigroups.LocalFourier
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt

/-! The complex TY datum in Proposition 7C.4. The nonidentity label is the
additive class of one, written multiplicatively. Both square roots of two
occur as loop parameters. -/

namespace TYSemigroups.ComplexOrderTwo

abbrev C₂ := Multiplicative (ZMod 2)

/-- The nonidentity label. -/
def g : C₂ := Multiplicative.ofAdd 1

theorem g_ne_one : g ≠ 1 := by decide

@[simp] theorem g_mul_g : g * g = 1 := by decide

theorem cases_eq (a : C₂) : a = 1 ∨ a = g :=
  (by decide : ∀ a : C₂, a = 1 ∨ a = g) a

private def entry (a b : C₂) : ℂˣ := if a = 1 ∨ b = 1 then 1 else -1

private def character (a : C₂) : C₂ →* ℂˣ where
  toFun := entry a
  map_one' := by simp [entry]
  map_mul' b c := by
    rcases cases_eq a with rfl | rfl <;> rcases cases_eq b with rfl | rfl <;>
      rcases cases_eq c with rfl | rfl <;> simp [entry, g_ne_one]

/-- The symmetric bicharacter with value -1 at (g,g). -/
def bicharacter : TYBicharacter C₂ ℂ where
  pairing :=
    { toFun := character
      map_one' := by
        ext b
        change (entry 1 b : ℂ) = 1
        simp [entry]
      map_mul' := by
        intro a b
        apply MonoidHom.ext
        intro c
        change entry (a*b) c = entry a c * entry b c
        rcases cases_eq a with rfl | rfl <;> rcases cases_eq b with rfl | rfl <;>
          rcases cases_eq c with rfl | rfl <;> simp [entry, g_ne_one] }
  symmetric a b := by
    change entry a b = entry b a
    simp [entry, or_comm]
  nondegenerate a ha := by
    rcases cases_eq a with h | rfl
    · exact (ha h).elim
    · refine ⟨g, ?_⟩
      change entry g g ≠ 1
      simp only [entry, g_ne_one, or_self, if_false]
      intro h
      have h' : (-1 : ℂ) = 1 := congrArg Units.val h
      have hr := congrArg Complex.re h'
      exact (ne_of_lt (lt_trans (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1)) zero_lt_one)) hr

@[simp] theorem value_g_g : bicharacter.value g g = -1 := by
  change (entry g g : ℂ) = -1
  simp [entry, g_ne_one]

/-- For the paper's parameter δ put τ = δ⁻¹. -/
theorem normalization {δ : ℂ} (hδ : δ ^ 2 = 2) :
    (Fintype.card C₂ : ℂ) * (δ⁻¹)^2 = 1 := by
  have hc : Fintype.card C₂ = 2 := by decide
  rw [hc, inv_pow, hδ]
  norm_num

/-- The positive real square root embedded in the complex field. -/
noncomputable def sqrtTwo : ℂ := (Real.sqrt 2 : ℝ)

@[simp] theorem sqrtTwo_sq : sqrtTwo ^ 2 = 2 := by
  unfold sqrtTwo
  norm_cast
  exact Real.sq_sqrt (by norm_num)

@[simp] theorem neg_sqrtTwo_sq : (-sqrtTwo) ^ 2 = 2 := by simp

/-- The two allowed loop parameters are precisely the two real square roots
embedded in ℂ. -/
theorem parameter_iff (δ : ℂ) : δ ^ 2 = 2 ↔ δ = sqrtTwo ∨ δ = -sqrtTwo := by
  rw [← sqrtTwo_sq, sq_eq_sq_iff_eq_or_eq_neg]

end TYSemigroups.ComplexOrderTwo
