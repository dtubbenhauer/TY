import TYSemigroups.FusionRules
import Mathlib.Data.Real.Sqrt

/-! The unique positive real dimension function on the semigroup fusion rules.
Its values refer to the simples regardless of the characteristic of the diagram field. -/
namespace TYSemigroups.FusionRules
variable {A S : Type*} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

/-- The positive real character of the fusion rules in Proposition 5D.7. -/
noncomputable def positiveDimension {A : Type*} [Fintype A] : Option S → ℝ
  | some _ => 1
  | none => Real.sqrt (Fintype.card A)

/-- The equations use the actual output multiset, retaining multiplicity. -/
def IsPositiveDimension (d : Option S → ℝ) : Prop :=
  (∀ t, 0 < d t) ∧ ∀ x y, d x * d y = ((simple I x y).map d).sum

theorem isPositiveDimension_iff (d : Option S → ℝ) :
    IsPositiveDimension I d ↔ d = positiveDimension (A := A) := by
  classical
  have hN : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rintro ⟨hp,hm⟩
    have hb (s : S) : d (some s) = 1 := by
      have h := hm (some s) none
      simpa only [simple, Multiset.map_singleton, Multiset.sum_singleton] using
        (mul_right_cancel₀ (hp none).ne' (h.trans (by simp [simple])))
    have hr := hm none none
    have eq : (d none)^2 = Fintype.card A := by
      simpa [sq, simple, Multiset.map_map, Function.comp_def, hb] using hr
    funext x
    cases x with
    | some s => exact hb s
    | none => exact (Real.sqrt_sq (hp none).le).symm.trans (congrArg Real.sqrt eq)
  · rintro rfl
    constructor
    · intro t
      cases t <;> simp [positiveDimension,Real.sqrt_pos.mpr hN]
    · intro x y
      cases x <;> cases y <;> simp [simple, positiveDimension, Multiset.map_map, Function.comp_def,
        ← sq, Real.sq_sqrt hN.le]
end TYSemigroups.FusionRules
