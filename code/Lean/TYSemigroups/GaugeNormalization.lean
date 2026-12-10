import TYSemigroups.BlackCocycle

/-!
# The normalizing vertex gauges

In Lemmas 4B.3–4B.4 the three functions below rescale the black, red-red
and right-absorption projections; left-absorption projections stay fixed.
This is the scalar argument starting at four particular cases of (4B.2),
before passing to Table 1. The coefficient group `H` may be `kˣ`.
-/

namespace TYSemigroups.VertexGauge

variable {G H : Type*} [Group G] [CommGroup H]

/-- The four scalar rows of the raw pentagon used for normalization. In the
last three rows, writing intermediate black labels as products avoids group
division. The unit equations refer to strict normalized unit vertices. -/
structure RawNormalizationRows (ω : G → G → G → H) (u v B E : G → G → H) : Prop where
  abcm (a b c) : ω a b c * u a (b * c) * u b c = u (a * b) c * u a b
  abmm (a b c) : B b (b * c) * B a (a * (b * c)) * u a b = ω a b c * B (a * b) ((a * b) * c)
  ammb (a b c) : E c (b * c) * ω a b c * B a (a * b) = B a ((a * b) * c) * E c ((a * b) * c)
  mmab (a b c) : v b c * E c ((a * b) * c) * E b (a * b) = E (b * c) (a * (b * c)) * ω a b c
  omega_left (a b) : ω 1 a b = 1
  omega_middle (a b) : ω a 1 b = 1
  omega_right (a b) : ω a b 1 = 1
  u_left (a) : u 1 a = 1
  u_right (a) : u a 1 = 1
  B_unit : B 1 1 = 1
  E_unit : E 1 1 = 1

/-- Formula (4A.8) at the five coefficient types of (4B.5), with gauges
`z a b` on black vertices, `q x` on red-red vertices, and `r a` on right
absorption vertices. All black and absorption vertices with a unit input
keep scalar one. -/
structure Normalizes (ω : G → G → G → H) (u v B E : G → G → H)
    (z : G → G → H) (q r : G → H) : Prop where
  black_unit_left (a) : z 1 a = 1
  black_unit_right (a) : z a 1 = 1
  right_unit : r 1 = 1
  black (a b c) : z b c * z a (b * c) / (z a b * z (a * b) c) * ω a b c = 1
  leftAbs (a b) : u a b / z a b = 1
  rightAbs (a b) : z a b * r (a * b) / (r a * r b) * v a b = 1
  leftChannel (a x) : q (a⁻¹ * x) * z a (a⁻¹ * x) / q x * B a x = 1
  rightChannel (b x) : r b * q x / (q (x * b⁻¹) * z (x * b⁻¹) b) * E b x = 1

namespace RawNormalizationRows

variable {ω : G → G → G → H} {u v B E : G → G → H} (p : RawNormalizationRows ω u v B E)
include p

/-- The black cocycle is the coboundary of the inverse absorption coefficient. -/
theorem omega_eq_coboundary :
    ω = BlackCocycle.coboundary (fun a b => (u a b)⁻¹) := by
  funext a b c
  apply Additive.ofMul.injective
  have h := congrArg Additive.ofMul (p.abcm a b c)
  simp only [BlackCocycle.coboundary, ofMul_inv, ofMul_div, ofMul_mul] at h ⊢
  linear_combination (norm := abel) h

/-- The black gauge in Lemma 4B.3 simultaneously kills ω and u. -/
theorem trivializeBlack (a b c : G) :
    u b c * u a (b * c) / (u a b * u (a * b) c) * ω a b c = 1 ∧ u a b / u a b = 1 := by
  refine ⟨?_, div_self' _⟩
  apply Additive.ofMul.injective
  have hp := congrArg Additive.ofMul (p.abcm a b c)
  simp only [ofMul_mul, ofMul_div, ofMul_one] at hp ⊢
  linear_combination (norm := abel) hp

/-- Lemma 4B.4 at the level of scalar pentagons. The chosen gauges are
explicit; in particular no condition on a cohomology class is assumed. -/
theorem normalizingGauge :
    Normalizes ω u v B E u (fun x => B x x) (fun a => (E a a * B a a)⁻¹) := by
  have hB (a b : G) : B b b * B a (a * b) * u a b = B (a * b) (a * b) := by
    simpa only [mul_one, p.omega_right, one_mul] using p.abmm a b 1
  have hE (a b : G) : E b b * B a a = B a (a * b) * E b (a * b) := by
    simpa only [one_mul, mul_one, p.omega_middle] using p.ammb a 1 b
  have hv (a b : G) : v a b * E b (a * b) * E a a = E (a * b) (a * b) := by
    simpa only [one_mul, mul_one, p.omega_left] using p.mmab 1 a b
  refine ⟨p.u_left, p.u_right, ?_, fun a b c => (p.trivializeBlack a b c).1,
    fun a b => div_self' _, ?_, ?_, ?_⟩
  · simp [p.B_unit, p.E_unit]
  · intro a b
    apply Additive.ofMul.injective
    have hb := congrArg Additive.ofMul (hB a b)
    have he := congrArg Additive.ofMul (hE a b)
    have hval := congrArg Additive.ofMul (hv a b)
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one] at hb he hval ⊢
    linear_combination (norm := abel) hb + he + hval
  · intro a x
    have hb := congrArg Additive.ofMul (hB a (a⁻¹ * x))
    simp only [mul_inv_cancel_left] at hb
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_one] at hb ⊢
    linear_combination (norm := abel) hb
  · intro b x
    have hb := congrArg Additive.ofMul (hB (x * b⁻¹) b)
    have he := congrArg Additive.ofMul (hE (x * b⁻¹) b)
    simp only [inv_mul_cancel_right] at hb he
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one] at hb he ⊢
    linear_combination (norm := abel) -hb - he

end RawNormalizationRows
end TYSemigroups.VertexGauge
