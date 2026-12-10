import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Black reassociation scalars

Equations (2A.1) and (2A.2) make sense on a semigroup without a unit. The
coefficients form an abelian group, in particular the units of the ground
field. The same proof covers fusion trees, whose moves use inverse scalars.
-/

namespace TYSemigroups.BlackCocycle

variable {S H : Type*} [Semigroup S] [CommGroup H]

/-- Equality of scalar products on the two routes of the black pentagon. -/
def IsCocycle (ω : S → S → S → H) : Prop :=
  ∀ r s t u, ω s t u * ω r (s * t) u * ω r s t = ω (r * s) t u * ω r s (t * u)

/-- The coboundary of the vertex rescalings in the convention of (2A.2). -/
def coboundary (z : S → S → H) (r s t : S) : H :=
  z s t * z r (s * t) / (z (r * s) t * z r s)

theorem coboundary_isCocycle (z : S → S → H) : IsCocycle (coboundary z) := by
  intro r s t u
  apply Additive.ofMul.injective
  simp only [coboundary, ofMul_mul, ofMul_div, mul_assoc]
  abel

/-- Rescaling black vertices preserves the four-letter pentagon. -/
theorem changeGauge {ω : S → S → S → H} (hω : IsCocycle ω) (z : S → S → H) :
    IsCocycle (fun r s t => ω r s t * coboundary z r s t) := by
  intro r s t u
  apply Additive.ofMul.injective
  have h := congrArg Additive.ofMul (hω r s t u)
  have hz := congrArg Additive.ofMul (coboundary_isCocycle z r s t u)
  simp only [ofMul_mul] at h hz ⊢
  linear_combination (norm := abel) h + hz

/-- The fusion convention (inverse coefficients in (2C.3)) satisfies the
same pentagon as the splitting convention (2C.4). -/
theorem inverse_pentagon {ω : S → S → S → H} (hω : IsCocycle ω) :
    IsCocycle (fun r s t => (ω r s t)⁻¹) := by
  intro r s t u
  simpa only [mul_inv_rev, mul_comm, mul_assoc, mul_left_comm] using
    congrArg (fun x : H => x⁻¹) (hω r s t u)

end TYSemigroups.BlackCocycle
