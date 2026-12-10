import TYSemigroups.BraidingVertices
import TYSemigroups.ComplexOrderTwoData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The actual crossing of Example 8B.10. The second factor is the
multiplicative monoid of F₂, so its product is the minimum of the bits. -/
namespace TYSemigroups.Examples.BraidingOutsideIdeal
open ComplexOrderTwo Diagram Diagram.Braiding
noncomputable section

abbrev S := C₂ × ZMod 2
def ideal : GroupIdeal C₂ S where
  incl := {toFun a := (a,0), map_mul' := by intros; simp}
  incl_injective := fun _ _ h => congrArg Prod.fst h
  left_closed s a := ⟨s.1*a,Prod.ext rfl (mul_zero _).symm⟩
  right_closed a s := ⟨a*s.1,Prod.ext rfl (zero_mul _).symm⟩

def outside : S := (g,1)

theorem outside_not_in_ideal : outside ∉ Set.range ideal.incl := by
  rintro ⟨a,ha⟩
  exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.snd ha)

theorem outside_retracts : ideal.retraction outside = g := by
  apply ideal.incl_injective
  rw [ideal.incl_retraction]
  change (g*1,1*(0:ZMod 2)) = (g,0)
  simp

private def minusI : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)

def q : bicharacter.Refinement where
  q a := if a=1 then 1 else minusI
  twist a b := by
    rcases cases_eq a with rfl | rfl <;> rcases cases_eq b with rfl | rfl <;> simp [g_ne_one]
    apply Units.ext
    change (1 : ℂ) = (-Complex.I)*(-Complex.I)*bicharacter.value g g
    simp

private theorem gauss : q.gauss = 1-Complex.I := by
  classical
  have univ : (Finset.univ : Finset C₂) = {1,g} := by ext a; simp [cases_eq a]
  simp [TYBicharacter.Refinement.gauss, univ, q, g_ne_one, Ne.symm g_ne_one, minusI, sub_eq_add_neg]

/-- The paper's choice exp(−πi/8). -/
def beta : ℂˣ := Units.mk0 (Complex.exp ((-(Real.pi:ℂ)/8)*Complex.I)) (Complex.exp_ne_zero _)

theorem beta_sq : (beta : ℂ)^2 = sqrtTwo⁻¹*q.gauss := by
  rw [gauss]
  change Complex.exp _ ^ 2 = _
  rw [← Complex.exp_nat_mul]
  have angle : ((2:ℕ):ℂ) * ((-(Real.pi:ℂ)/8)*Complex.I) =
      (↑(-(Real.pi/4)) : ℂ)*Complex.I := by push_cast; ring
  rw [angle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hr := sqrtTwo_sq
  have hn : sqrtTwo ≠ 0 := by intro hz; rw [hz] at hr; norm_num at hr
  change (↑(Real.sqrt 2 / 2) : ℂ) + (↑(-(Real.sqrt 2 / 2)) : ℂ) * Complex.I = _
  push_cast
  change sqrtTwo/2 + -(sqrtTwo/2)*Complex.I = sqrtTwo⁻¹*(1-Complex.I)
  field_simp
  linear_combination (1-Complex.I)*hr

def parameters : bicharacter.BraidingParameters sqrtTwo⁻¹ := ⟨q,beta,beta_sq⟩

private theorem exp_two : ∀ a : C₂, a*a=1 := by decide
local notation "H" => normalization sqrtTwo_sq
local notation "D" => globalRelations ideal bicharacter sqrtTwo⁻¹

def braiding : (additiveSemigroupal D).Braiding :=
  (diagramBraidingEquiv ideal bicharacter H mul_comm exp_two).symm parameters

/-- The black input (g,1) lies outside A. The morphism crosses it past m
by fusing to m and splitting back in the reverse order, times −i. -/
theorem outside_red_crossing :
    crossingAt ideal bicharacter braiding (some outside) none =
      (-Complex.I) • compQ D
        (ofRaw D (.proj (some outside) none ⟨none,by simp [outputs,FusionRules.simple]⟩))
        (ofRaw D (.incl none (some outside) ⟨none,by simp [outputs,FusionRules.simple]⟩)) := by
  classical
  rw [crossing_expansion ideal bicharacter H braiding mul_comm]
  let o : outputs ideal (some outside) none := ⟨none,by simp [outputs,FusionRules.simple]⟩
  rw [Finset.sum_eq_single o]
  · rw [diagram_coefficients ideal bicharacter H braiding mul_comm exp_two]
    simp [braiding, normalCoefficients, Coefficients.value, o, outside_retracts, parameters, q, g_ne_one, minusI]
  · rintro ⟨v,hv⟩ _ hn
    have h : v = none := by simpa [outputs,FusionRules.simple] using hv
    exact (hn (Subtype.ext h)).elim
  · simp

end
end TYSemigroups.Examples.BraidingOutsideIdeal
