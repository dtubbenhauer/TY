import TYSemigroups.BraidClosureFraming
import TYSemigroups.Examples.BraidingOutsideIdeal

/-! Lemma 8F.4 and Examples 8F.3 and 8F.5. We choose the Ising braiding on
the group-ideal category itself, with the published complex exponential β. -/
namespace TYSemigroups.Examples.IsingClosure
open ComplexOrderTwo BraidingOutsideIdeal Diagram Diagram.Braiding Diagram.BraidClosure Complex
noncomputable section

local notation "J" => GroupIdeal.whole C₂
local notation "D" => globalRelations J bicharacter sqrtTwo⁻¹
local notation "normTY" => normalization sqrtTwo_sq
local instance : Fact ((Fintype.card C₂ : ℂ) * (sqrtTwo⁻¹)^2=1) := ⟨normTY⟩

/-- The genuine local additive braiding for q(g)=-i and β=exp(-πi/8). -/
def crossing : (additiveSemigroupal D).Braiding :=
  (diagramBraidingEquiv J bicharacter normTY mul_comm (by decide)).symm parameters

theorem recovered : parametersOfDiagram J bicharacter normTY crossing = parameters :=
  (diagramBraidingEquiv J bicharacter normTY mul_comm (by decide)).apply_symm_apply _

/-- The canonical pivotal sign for the positive square root of two is +1. -/
theorem redDimension_plus : Pivotal.redDimension (Pivotal.plusSign ℂ) sqrtTwo⁻¹ = sqrtTwo := by
  simp [Pivotal.redDimension, Pivotal.plusSign]

/-- The scalar is defined by taking the full categorical trace of the
integer power of the crossing with the plus pivotal structure. -/
abbrev H (r : ℤ) : ℂ := value J bicharacter crossing (Pivotal.plusSign ℂ) r

private lemma qg : (parameters.q g : ℂ) = -I := by
  simp [parameters, q, g_ne_one]
  rfl

/-- Lemma 8F.4 including all inverse braids. -/
theorem integer_closure (r : ℤ) : H r = (beta : ℂ)^r * (1 + I^r) := by
  rw [H, value_eq, recovered]
  have U : (Finset.univ : Finset C₂) = {1,g} := by decide
  have hg : (1:C₂) ∉ ({g} : Finset C₂) := by simp [Ne.symm g_ne_one]
  rw [U, Finset.sum_insert hg, Finset.sum_singleton, parameters.toRefinement.q_one, qg]
  have hI : (-I)⁻¹ = I := by rw [inv_neg, Complex.inv_I, neg_neg]
  simp only [Units.val_one, one_zpow, zpow_neg (-I) r, ← inv_zpow, hI]
  rfl

/-- Powers of the specified complex beta, without a numerical approximation. -/
theorem beta_four : (beta : ℂ)^4 = -I := by
  change exp _ ^ 4 = _
  rw [← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * ((-(Real.pi:ℂ)/8)*I) = (-((Real.pi:ℂ)/2)*I) := by push_cast; ring
  rw [h, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem beta_eight : (beta : ℂ)^8 = -1 := by
  rw [show (8:ℕ) = 4*2 from rfl, pow_mul, beta_four, neg_sq, Complex.I_sq]

private theorem root_four : I^(4:ℤ)=1 := by
  change I^(4:ℕ)=1
  rw [show (4:ℕ)=2*2 by decide, pow_mul, Complex.I_sq]
  norm_num

private theorem root_eight : I^(8:ℤ)=1 := by
  rw [show (8:ℤ)=4*2 by decide, zpow_mul, root_four, one_zpow]

theorem hopf_value : H 2 = 0 := by
  rw [integer_closure]
  rw [show I^(2:ℤ) = -1 from Complex.I_sq]
  simp

theorem linking_two_value : H 4 = -2*I := by
  rw [H, linking_two, recovered]
  change (Fintype.card C₂ : ℂ) * (beta : ℂ)^4 = _
  rw [show Fintype.card C₂=2 by decide, beta_four]
  push_cast
  ring

/-- Framing +1 contributes one positive twist. Removing it gives √2. -/
theorem unknot_value : (beta : ℂ) * H 1 = sqrtTwo := by
  have h := unknot_zeroFramed J bicharacter crossing (Pivotal.plusSign ℂ)
  rw [recovered, redDimension_plus] at h
  simpa [Pivotal.plusSign, parameters, H] using h

/-- The normalized zero-framed positive trefoil in this braiding is -1. -/
theorem trefoil_value : ((beta : ℂ)^3 * H 3) / sqrtTwo = -1 := by
  have h := normalized_trefoil_eq J bicharacter crossing (Pivotal.plusSign ℂ)
  rw [recovered, redDimension_plus] at h
  simpa [Pivotal.plusSign, parameters, H, beta_eight] using h

/-- The framing-one unknot is √2 exp(πi/8), before removing its twist. -/
theorem one_crossing : H 1 = sqrtTwo * exp (((Real.pi:ℂ)/8)*I) := by
  have hneg : (beta : ℂ)⁻¹ = exp (((Real.pi:ℂ)/8)*I) := by
    change (exp _)⁻¹ = _
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [← hneg, ← unknot_value, mul_comm (beta : ℂ), mul_assoc,
    mul_inv_cancel₀ beta.ne_zero, mul_one]

/-- Corrected trefoil in the unnormalized convention of the paper. -/
theorem trefoil_unnormalized : (beta : ℂ)^3 * H 3 = -sqrtTwo := by
  have hn : sqrtTwo ≠ 0 := by intro h; have hs := sqrtTwo_sq; simp [h] at hs
  have h := (div_eq_iff hn).mp trefoil_value
  simpa using h

/-- The framing-three trefoil is √2 exp(-5πi/8). -/
theorem three_crossings : H 3 = sqrtTwo * exp ((-(5:ℂ)*(Real.pi:ℂ)/8)*I) := by
  have h5 : exp ((-(5:ℂ)*(Real.pi:ℂ)/8)*I) = (beta : ℂ)^5 := by
    change _ = (exp _)^5
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h5]
  apply mul_left_cancel₀ (pow_ne_zero 3 beta.ne_zero)
  rw [trefoil_unnormalized, mul_left_comm, ← pow_add, show (3:ℕ)+5=8 by decide, beta_eight, mul_neg_one]

/-- The same zero-framed trefoil evaluated with actual inverse twist coupons. -/
theorem trefoil_categorical :
    framedValue J bicharacter crossing ((diagramBalanceEquiv J bicharacter normTY crossing).symm
      (Pivotal.plusSign ℂ)) (-3) 3 = -sqrtTwo := by
  rw [trefoil_diagram, Equiv.apply_symm_apply, recovered, redDimension_plus]
  change sqrtTwo * (beta : ℂ)^8 = _
  rw [beta_eight, mul_neg_one]

/-- Cancellation on every even writhe congruent to two mod four. -/
theorem vanishes_four_mul_add_two (k : ℤ) : H (4*k+2)=0 := by
  rw [integer_closure, zpow_add₀ Complex.I_ne_zero, zpow_mul, root_four, one_zpow, one_mul]
  rw [show I^(2:ℤ) = -1 from Complex.I_sq]
  simp

theorem shift_eight (r : ℤ) : H (r+8) = -H r := by
  rw [integer_closure, integer_closure, zpow_add₀ beta.ne_zero, zpow_add₀ Complex.I_ne_zero,
    root_eight, mul_one, show (beta:ℂ)^(8:ℤ) = -1 from beta_eight]
  ring

theorem period_sixteen (r : ℤ) : H (r+16) = H r := by
  rw [show r+16=r+8+8 by omega, shift_eight, shift_eight, neg_neg]

end
end TYSemigroups.Examples.IsingClosure
