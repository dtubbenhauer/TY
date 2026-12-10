import TYSemigroups.PentagonComponents
import TYSemigroups.LocalPentagon

/-!
# Reading Table 1 from the component equation

For a normalized set of coefficients we evaluate (4B.2) at each of the ten
non-tautological input patterns. In the four-red case the middle-channel sum
is retained. In the other cases it has a single admissible term.
-/

namespace TYSemigroups.VertexGauge.RawCoefficients

variable {G k : Type*} [Group G] [Field k] [Fintype G] [DecidableEq G]
variable {χ d : G → G → kˣ} {T : Matrix G G k}

/-- Necessity in Lemma 4C.1 at the level of component equations. -/
theorem normalRows_of_componentPentagon
    (h : (normalized χ d T).ComponentPentagon) : NormalPentagonRows χ d T := by
  classical
  constructor
  · constructor
    · intro a b c
      apply Units.ext
      have H := h (some a) (some b) none (some c) (some (a * b)) none none none none
      simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H.symm
    · intro a b c
      apply Units.ext
      have H := h (some a) none (some b) (some c) none none (some (b * c)) none none
      simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H.symm
    · intro a x y
      have general (z : G) : T y z = (χ a y : k) * T y (a * z) := by
        have H := h (some a) none none none none (some (a * z)) (some y) none none
        simpa [sumMiddle, entry, admissible, scalar, normalized] using H
      simpa using general (a⁻¹ * x)
    · intro a x y
      have H := h none (some a) none none none (some x) (some y) (some (a * y)) none
      simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H
    · intro a x y
      have H := h none none (some a) none (some x) (some (x * a)) none (some y) none
      simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H
    · intro a x y
      have general (z : G) : T z x = (χ x a : k) * T (z * a) x := by
        have H := h none none none (some a) (some x) none none (some (z * a)) none
        simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H
      simpa using general (y * a⁻¹)
  · intro a b x
    have general (z : G) : d b (a * z) = χ a b * d b z := by
      apply Units.ext
      have H := h (some a) none (some b) none none none none (some z) (some (a * z))
      simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H.symm
    simpa using general (a⁻¹ * x)
  · intro a b x
    apply Units.ext
    have H := h none (some a) (some b) none none none none none (some x)
    simpa [sumMiddle, entry, admissible, scalar, normalized] using H
  · intro a b x
    have general (z : G) : d a (z * b) = d a z * χ a b := by
      apply Units.ext
      have H := h none (some a) none (some b) none (some z) none none (some (z * b))
      simpa [sumMiddle, entry, admissible, scalar, normalized, mul_comm] using H.symm
    simpa using general (x * b⁻¹)
  · intro a c x
    have H := h none none none none (some a) none (some c) none (some x)
    by_cases hac : a * c = x <;>
      simpa [sumMiddle, entry, admissible, scalar, normalized, hac] using H

end TYSemigroups.VertexGauge.RawCoefficients
