import TYSemigroups.Examples.BraidingOutsideIdeal
import TYSemigroups.BalanceClassification
import TYSemigroups.RedCrossingSquare

/-! The four complex phase rows following (8D.5), in units of πi/8. The
two signs in a row specify τ and q(g); a separate sign chooses the square
root β. The twist always uses the positive-dimensional pivotal structure. -/

open CategoryTheory
namespace TYSemigroups.Examples.IsingPhaseTable
open ComplexOrderTwo Diagram Diagram.Braiding Complex
noncomputable section

inductive Polarity | plus | minus

def sign : Polarity → Pivotal.Sign ℂ
  | .plus => Pivotal.plusSign ℂ
  | .minus => Pivotal.minusSign ℂ

def tau (ν : Polarity) : ℂ := ((sign ν).val : ℂ) * sqrtTwo⁻¹

def qg : Polarity → ℂˣ
  | .plus => Units.mk0 I I_ne_zero
  | .minus => Units.mk0 (-I) (neg_ne_zero.mpr I_ne_zero)

/-- First index ν, second index the sign of q(g)/i. -/
def betaExponent : Polarity → Polarity → ℤ
  | .plus, .minus => -1
  | .plus, .plus => 1
  | .minus, .minus => 3
  | .minus, .plus => 5

def twistExponent : Polarity → Polarity → ℤ
  | .plus, .minus => 1
  | .plus, .plus => -1
  | .minus, .minus => 5
  | .minus, .plus => 3

def phase (n : ℤ) : ℂ := exp ((n : ℂ) * (Real.pi : ℂ) / 8 * I)

theorem phase_add (n m : ℤ) : phase n * phase m = phase (n+m) := by
  unfold phase
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem phase_eight : phase 8 = -1 := by
  unfold phase
  convert exp_pi_mul_I using 1
  congr 1
  norm_num

private theorem phase_two : phase 2 = sqrtTwo⁻¹*(1+I) := by
  unfold phase
  have angle : ((2 : ℤ) : ℂ) * (Real.pi : ℂ) / 8 = ↑(Real.pi/4) := by push_cast; ring
  rw [angle, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hn : sqrtTwo ≠ 0 := by intro h; have hs := sqrtTwo_sq; simp [h] at hs
  push_cast
  change sqrtTwo/2 + sqrtTwo/2*I = sqrtTwo⁻¹*(1+I)
  field_simp
  linear_combination (1+I)*sqrtTwo_sq

private theorem phase_neg_two : phase (-2) = sqrtTwo⁻¹*(1-I) := by
  unfold phase
  have angle : ((-2 : ℤ) : ℂ) * (Real.pi : ℂ) / 8 = ↑(-(Real.pi/4)) := by push_cast; ring
  rw [angle, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hn : sqrtTwo ≠ 0 := by intro h; have hs := sqrtTwo_sq; simp [h] at hs
  push_cast
  change sqrtTwo/2 + -(sqrtTwo/2)*I = sqrtTwo⁻¹*(1-I)
  field_simp
  linear_combination (1-I)*sqrtTwo_sq

def refinement (q : Polarity) : bicharacter.Refinement where
  q a := if a = 1 then 1 else qg q
  twist a b := by
    rcases cases_eq a with rfl | rfl <;> rcases cases_eq b with rfl | rfl <;> simp [g_ne_one]
    apply Units.ext
    change (1 : ℂ) = (qg q : ℂ) * (qg q : ℂ) * bicharacter.value g g
    cases q <;> simp [qg]

private theorem sum_two {M : Type*} [AddCommMonoid M] (f : C₂ → M) :
    ∑ a, f a = f 1 + f g := by
  rw [show (Finset.univ : Finset C₂) = {1,g} by decide,
    Finset.sum_insert (by decide : (1:C₂) ∉ ({g} : Finset C₂)), Finset.sum_singleton]

theorem gauss (q : Polarity) : (refinement q).gauss = 1 + (qg q : ℂ) := by
  rw [TYBicharacter.Refinement.gauss, sum_two]
  simp [refinement, g_ne_one]

theorem phase_square (ν q : Polarity) :
    phase (betaExponent ν q)^2 = tau ν * (refinement q).gauss := by
  rw [gauss, sq, phase_add]
  cases ν <;> cases q
  · simpa [betaExponent, tau, sign, qg, Pivotal.plusSign] using phase_two
  · simpa [betaExponent, tau, sign, qg, Pivotal.plusSign, sub_eq_add_neg] using phase_neg_two
  · change phase (8+2) = _
    rw [← phase_add, phase_eight, phase_two]
    simp [tau, sign, qg, Pivotal.minusSign]
  · change phase (8+(-2)) = _
    rw [← phase_add, phase_eight, phase_neg_two]
    simp [tau, sign, qg, Pivotal.minusSign, sub_eq_add_neg]

def beta (ν q : Polarity) (ε : Pivotal.Sign ℂ) : ℂˣ :=
  ε.val * Units.mk0 (phase (betaExponent ν q)) (exp_ne_zero _)

def parameters (ν q : Polarity) (ε : Pivotal.Sign ℂ) : bicharacter.BraidingParameters (tau ν) where
  toRefinement := refinement q
  β := beta ν q ε
  beta_sq := by
    change ((ε.val : ℂ) * phase (betaExponent ν q))^2 = _
    rw [mul_pow, Pivotal.val_sq, one_mul, phase_square]

theorem normalized (ν : Polarity) : (Fintype.card C₂ : ℂ) * (tau ν)^2 = 1 := by
  simpa only [tau, mul_pow, Pivotal.val_sq, one_mul] using normalization sqrtTwo_sq

abbrev J := GroupIdeal.whole C₂

abbrev diagrams (ν : Polarity) := globalRelations J bicharacter (tau ν)

def braiding (ν q : Polarity) (ε : Pivotal.Sign ℂ) : (additiveSemigroupal (diagrams ν)).Braiding :=
  (diagramBraidingEquiv J bicharacter (normalized ν) mul_comm (by decide)).symm (parameters ν q ε)

theorem recovered (ν q : Polarity) (ε : Pivotal.Sign ℂ) :
    parametersOfDiagram J bicharacter (normalized ν) (braiding ν q ε) = parameters ν q ε :=
  (diagramBraidingEquiv J bicharacter (normalized ν) mul_comm (by decide)).apply_symm_apply _

/-- On the unit and g channels the two coefficients of the actual crossing
are β and β/q(g), including simultaneous multiplication of both by ε. -/
theorem red_crossing_table (ν q : Polarity) (ε : Pivotal.Sign ℂ) :
    redCrossing J bicharacter (braiding ν q ε) =
      ((ε.val : ℂ) * phase (betaExponent ν q)) •
        (RedSites.binary (diagrams ν) 1 + (qg q : ℂ)⁻¹ • RedSites.binary (diagrams ν) g) := by
  rw [redCrossing_eq_sum J bicharacter (normalized ν), recovered, sum_two]
  simp [parameters, refinement, beta, g_ne_one, smul_add, smul_smul, div_eq_mul_inv]

/-- In both signs of τ the canonical sign is ν, giving positive dimension √2. -/
theorem canonical_sign (ν : Polarity) : sign ν = Pivotal.positiveSign (normalized ν) := by
  apply (Pivotal.redDimension_positive_iff (normalized ν) _).mp
  have hd : Pivotal.redDimension (sign ν) (tau ν) = sqrtTwo := by
    cases ν <;> simp [Pivotal.redDimension, tau, sign, Pivotal.plusSign, Pivotal.minusSign]
  rw [hd]
  exact ⟨Real.sqrt_pos.mpr (by norm_num), rfl⟩

def twist (ν q : Polarity) (ε : Pivotal.Sign ℂ) : Semigroupal.Balance (braiding ν q ε) :=
  (diagramBalanceEquiv J bicharacter (normalized ν) (braiding ν q ε)).symm
    (Pivotal.positiveSign (normalized ν))

theorem black_twist_table (ν q : Polarity) (ε : Pivotal.Sign ℂ) :
    (twist ν q ε).val.hom.app (balanceStrand J bicharacter (τ := tau ν) (some g)) =
      (-1 : ℂ) • 𝟙 _ := by
  rw [balance_black J bicharacter (normalized ν)]
  change bicharacter.value (J.retraction (J.incl g)) (J.retraction (J.incl g)) • _ = _
  rw [J.retraction_incl, value_g_g]

private theorem phase_product (ν q : Polarity) :
    phase (twistExponent ν q) * phase (betaExponent ν q) = ((sign ν).val : ℂ) := by
  rw [phase_add]
  cases ν <;> cases q
  · simp [phase, twistExponent, betaExponent, sign, Pivotal.plusSign]
  · simp [phase, twistExponent, betaExponent, sign, Pivotal.plusSign]
  · exact phase_eight
  · exact phase_eight

/-- Canonical twists on the actual red strand, in the paper's four rows.
The other choice of β multiplies each twist by −1. -/
theorem red_twist_table (ν q : Polarity) (ε : Pivotal.Sign ℂ) :
    (twist ν q ε).val.hom.app (balanceStrand J bicharacter (τ := tau ν) none) =
      ((ε.val : ℂ) * phase (twistExponent ν q)) • 𝟙 _ := by
  rw [twist, positiveBalance_red, recovered, ← canonical_sign]
  congr 1
  apply (div_eq_iff (beta ν q ε).ne_zero).mpr
  change _ = ((ε.val : ℂ) * phase (twistExponent ν q)) * ((ε.val : ℂ) * phase (betaExponent ν q))
  rw [mul_mul_mul_comm, ← sq, Pivotal.val_sq, one_mul, phase_product]

private theorem refinement_cases (Q : bicharacter.Refinement) : ∃ q, Q = refinement q := by
  have h : (Q.q g : ℂ)^2 = I^2 := by
    rw [I_sq, ← value_g_g]
    exact congrArg Units.val (Q.q_sq (by decide) g)
  obtain ⟨q, hq⟩ : ∃ q : Polarity, (Q.q g : ℂ) = (qg q : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨.plus, h⟩
    · exact ⟨.minus, h⟩
  refine ⟨q, TYBicharacter.Refinement.ext ?_⟩
  funext a
  rcases cases_eq a with rfl | rfl
  · rw [Q.q_one, (refinement q).q_one]
  · exact Units.ext (by simpa only [refinement, g_ne_one, if_false] using hq)

/-- Every actual braiding on the complex order-two category occurs in the
table for its given τ, with precisely the displayed square-root ambiguity. -/
theorem braiding_cases (ν : Polarity) (c : (additiveSemigroupal (diagrams ν)).Braiding) :
    ∃ q ε, c = braiding ν q ε := by
  let E := diagramBraidingEquiv J bicharacter (normalized ν) mul_comm (by decide)
  let P := E c
  obtain ⟨q, hQ⟩ := refinement_cases P.toRefinement
  have hβ : (P.β : ℂ)^2 = phase (betaExponent ν q)^2 := by
    rw [P.beta_sq, hQ, phase_square]
  obtain ⟨ε, he⟩ : ∃ ε : Pivotal.Sign ℂ, P.β = beta ν q ε := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ with h | h
    · exact ⟨Pivotal.plusSign ℂ, Units.ext (by simpa [beta, Pivotal.plusSign] using h)⟩
    · exact ⟨Pivotal.minusSign ℂ, Units.ext (by simpa [beta, Pivotal.minusSign] using h)⟩
  refine ⟨q, ε, E.injective ?_⟩
  change P = E (E.symm (parameters ν q ε))
  rw [Equiv.apply_symm_apply]
  exact TYBicharacter.BraidingParameters.ext (congrArg TYBicharacter.Refinement.q hQ) he

end
end TYSemigroups.Examples.IsingPhaseTable
