import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! The parameters of (7D.2), including characteristic two. -/
namespace TYSemigroups.Pivotal

abbrev Sign (k : Type*) [Field k] := {ρ : kˣ // ρ ^ 2 = 1}

variable (k : Type*) [Field k]

def plusSign : Sign k := ⟨1, one_pow _⟩
def minusSign : Sign k := ⟨-1, by simp⟩

theorem sign_cases (ρ : Sign k) : ρ = plusSign k ∨ ρ = minusSign k := by
  have h : (ρ.val : k) * (ρ.val : k) = 1 := by
    simpa only [sq, Units.val_mul, Units.val_one] using congrArg Units.val ρ.property
  rcases mul_self_eq_one_iff.mp h with hp | hm
  · exact Or.inl (Subtype.ext (Units.ext hp))
  · exact Or.inr (Subtype.ext (Units.ext hm))

private theorem minus_eq_plus : minusSign k = plusSign k ↔ ringChar k = 2 := by
  constructor
  · intro h
    exact neg_one_eq_one_iff.mp (congrArg (fun p : Sign k => (p.val : k)) h)
  · intro h
    exact Subtype.ext (Units.ext (neg_one_eq_one_iff.mpr h))

noncomputable instance signFintype : Fintype (Sign k) := by
  classical
  exact ⟨{plusSign k, minusSign k}, fun ρ => by simpa using sign_cases k ρ⟩

theorem card_sign : Nat.card (Sign k) = if ringChar k = 2 then 1 else 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  change ({plusSign k, minusSign k} : Finset _).card = _
  split_ifs with h
  · simp [(minus_eq_plus k).mpr h]
  · simp [Ne.symm (mt (minus_eq_plus k).mp h)]

variable {k}
theorem val_sq (ρ : Sign k) : (ρ.val : k) ^ 2 = 1 := by
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val ρ.property

end TYSemigroups.Pivotal
