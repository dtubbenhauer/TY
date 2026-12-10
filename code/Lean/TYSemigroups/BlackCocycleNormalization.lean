import TYSemigroups.BlackCocycle

/-! # Normalization for semigroup cohomology when the semigroup is a monoid

Every class in degree three has a normalized representative (§2A). Moreover
two normalized representatives related by an arbitrary vertex cochain are
related by a normalized one. All formulas keep the paper's convention ω dz.
-/

namespace TYSemigroups.BlackCocycle

variable {S H : Type*} [Monoid S] [CommGroup H]

/-- Normalization of a multiplicative 3-cocycle at the global identity. -/
def Normalized (ω : S → S → S → H) : Prop :=
  (∀ a b, ω 1 a b = 1) ∧ (∀ a b, ω a 1 b = 1) ∧ (∀ a b, ω a b 1 = 1)

/-- The monoid normalization uses only the two endpoint restrictions of ω. -/
def unitGauge (ω : S → S → S → H) (a b : S) : H :=
  ω a 1 1 / ω 1 1 b

/-- In each cohomology class there is a normalized representative. -/
theorem normalize_at_unit {ω : S → S → S → H} (h : IsCocycle ω) :
    let ω' := fun a b c => ω a b c * coboundary (unitGauge ω) a b c
    IsCocycle ω' ∧ Normalized ω' := by
  refine ⟨changeGauge h _, ?_⟩
  have left (a b : S) := congrArg Additive.ofMul (h 1 1 a b)
  have middle (a b : S) := congrArg Additive.ofMul (h a 1 1 b)
  have right (a b : S) := congrArg Additive.ofMul (h a b 1 1)
  have one := congrArg Additive.ofMul (h 1 1 1 1)
  simp only [one_mul, mul_one, ofMul_mul] at left middle right one
  refine ⟨?_, ?_, ?_⟩ <;> intro a b <;> apply Additive.ofMul.injective <;>
    simp only [unitGauge, coboundary, one_mul, mul_one, ofMul_div, ofMul_mul, ofMul_one]
  · linear_combination (norm := abel) left a b
  · linear_combination (norm := abel) -(middle a b) + one + one
  · linear_combination (norm := abel) right a b

/-- Between normalized representatives the cochain can be normalized without
altering its coboundary, hence without altering any associator coefficient. -/
theorem normalize_cochain {ω η : S → S → S → H} (hω : Normalized ω) (hη : Normalized η)
    (z : S → S → H) (hz : ∀ a b c, η a b c = ω a b c * coboundary z a b c) :
    ∃ z' : S → S → H, (∀ a, z' 1 a = 1 ∧ z' a 1 = 1) ∧
      ∀ a b c, η a b c = ω a b c * coboundary z' a b c := by
  refine ⟨fun a b => z a b / z 1 1, ?_, ?_⟩
  · intro a
    have l := congrArg Additive.ofMul (hz 1 1 a)
    have r := congrArg Additive.ofMul (hz a 1 1)
    simp only [hω.1, hη.1, hω.2.2, hη.2.2, coboundary, one_mul, mul_one,
      ofMul_div, ofMul_mul, ofMul_one] at l r
    constructor <;> apply Additive.ofMul.injective <;> simp only [ofMul_div, ofMul_one]
    · linear_combination (norm := abel) -l
    · linear_combination (norm := abel) r
  · intro a b c
    rw [hz]
    congr 1
    apply Additive.ofMul.injective
    simp only [coboundary, ofMul_div, ofMul_mul]
    abel

end TYSemigroups.BlackCocycle
