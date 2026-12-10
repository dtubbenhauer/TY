import TYSemigroups.Examples.KleinRibbonData
import TYSemigroups.BraidClosure

/-! The three rows of the final table in Examples 8G.2–3. The scalar
`BraidClosure.value` is the pivotal evaluation of a diagram, also at negative writhe. -/
namespace TYSemigroups.Examples.KleinRibbon
open Diagram Diagram.Braiding
open CategoryTheory
noncomputable section

local instance : Fact ((Fintype.card A : ℂ) * τ^2 = 1) := ⟨normalized⟩

abbrev H (d : Choice) (r : ℤ) := BraidClosure.value J (form d) (braiding d) (Pivotal.plusSign ℂ) r

private theorem beta_four (d : Choice) : (beta d : ℂ)^4 =
    (match d with | .alternating | .signedAlternating => 1 | .diagonal => -1) := by
  rw [show 4=2*2 by decide, pow_mul]
  cases d
  · simp [beta]
  · change (Complex.I^2)^2 = _
    simp
  · change (phase^2)^2 = _
    simp [phase_sq]

theorem beta_eight (d : Choice) : (beta d : ℂ)^8 = 1 := by
  rw [show 8=4*2 by decide, pow_mul, beta_four]
  cases d <;> norm_num

theorem hopf_table (d : Choice) : H d 2 =
    (match d with | .alternating => 4 | .signedAlternating => -4 | .diagonal => 0) := by
  rw [H, BraidClosure.value_mod_four, extracted]
  norm_num only [show (2:ℤ) % 4 = 2 by decide, reduceCtorEq, OfNat.ofNat_ne_zero, if_true, if_false,
    show ¬(2:ℤ)=1 by decide, zpow_ofNat]
  rw [sum_four]
  simp only [value_formula]
  cases d <;> norm_num [x,y,xy,bichar_right_one, parameters,beta, phase_sq, Complex.I_sq]
  change Complex.I^2 * 4 = -4
  norm_num

theorem fourth_power_table (d : Choice) : H d 4 =
    (match d with | .alternating | .signedAlternating => 4 | .diagonal => -4) := by
  rw [H, BraidClosure.value_mod_four, extracted]
  norm_num only [show (4:ℤ) % 4 = 0 by decide, if_true, zpow_ofNat, show Fintype.card A=4 by decide]
  change (beta d : ℂ)^4 * 4 = _
  rw [beta_four]
  cases d <;> norm_num

/-- The inverse cube of the canonical red twist removes the three units of
self-framing. All three examples give the same trefoil value 2. -/
theorem trefoil_table (d : Choice) : ((beta d : ℂ)⁻¹)^(-3 : ℤ) * H d 3 = 2 := by
  have eq := BraidClosure.trefoil_zeroFramed J (form d) (braiding d) (Pivotal.plusSign ℂ)
  rw [extracted] at eq
  change ((1:ℂ) / (beta d : ℂ))^(-3:ℤ) * H d 3 =
    Pivotal.redDimension (Pivotal.plusSign ℂ) τ * (beta d : ℂ)^8 at eq
  simpa [beta_eight, Pivotal.redDimension, Pivotal.plusSign] using eq

end
end TYSemigroups.Examples.KleinRibbon
