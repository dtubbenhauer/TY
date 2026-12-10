import TYSemigroups.BraidClosureIsing
import TYSemigroups.ThreeStrandCrossings
import TYSemigroups.ThreeRedSiteAction
import Mathlib.Data.Matrix.Notation

/-! The two complex positive crossings of Example 8C.2 on the ordered splitting
basis (1,g). A matrix row is an output channel and a column is an input channel. -/
namespace TYSemigroups.Examples.IsingClosure
open ComplexOrderTwo BraidingOutsideIdeal Diagram Diagram.ThreeRedTrees Complex
noncomputable section

local notation "J" => GroupIdeal.whole C₂
local notation "H" => normalization sqrtTwo_sq
local notation "D" => globalRelations J bicharacter sqrtTwo⁻¹

/-- Read a three-red diagram in the order of the two splitting trees printed in v1. -/
def splittingMatrix (f : RedSites.B D 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  (endThreeEquiv J bicharacter H f).submatrix ![1,g] ![1,g]

private theorem weight_g : (parameters.q g : ℂ) = -I := by
  simp [parameters, q, g_ne_one]
  rfl

private theorem phase_g : (beta : ℂ) * I = exp ((3*(Real.pi:ℂ)/8)*I) := by
  change exp _ * I = _
  calc
    _ = exp ((-(Real.pi:ℂ)/8)*I) * exp (((Real.pi:ℂ)/2)*I) := by rw [Complex.exp_pi_div_two_mul_I]
    _ = _ := by rw [← Complex.exp_add]; congr 1; ring

/-- The positive crossing on the first two strands has the two eigenphases of (8C.2). -/
theorem first_splitting_matrix :
    splittingMatrix (ThreeRedBraid.first J bicharacter crossing) =
      !![exp ((-(Real.pi:ℂ)/8)*I), 0; 0, exp ((3*(Real.pi:ℂ)/8)*I)] := by
  unfold splittingMatrix
  rw [ThreeRedBraid.first_matrix, recovered]
  ext i j
  fin_cases i <;> fin_cases j
  · change _ / (parameters.q 1 : ℂ) = (beta : ℂ)
    rw [parameters.toRefinement.q_one, Units.val_one, div_one]
    rfl
  · change (if 1 = g then (beta : ℂ) / (parameters.q 1 : ℂ) else 0) = (0 : ℂ)
    rw [if_neg (Ne.symm g_ne_one)]
  · change (if g = 1 then (beta : ℂ) / (parameters.q g : ℂ) else 0) = (0 : ℂ)
    rw [if_neg g_ne_one]
  · change (if g = g then (beta : ℂ) / (parameters.q g : ℂ) else 0) = _
    rw [if_pos rfl, weight_g, div_eq_mul_inv, inv_neg, Complex.inv_I, neg_neg]
    exact phase_g

private theorem half_sum : sqrtTwo⁻¹ / (beta : ℂ) = (beta : ℂ)/2 * (1+I) := by
  apply (div_eq_iff beta.ne_zero).mpr
  have hs : (beta:ℂ)^2 = sqrtTwo⁻¹*(1-I) := by
    have G : q.gauss = 1-I := by
      have h : (Finset.univ : Finset C₂) = {1,g} := by decide
      rw [TYBicharacter.Refinement.gauss, h, Finset.sum_insert (by decide : (1:C₂) ∉ ({g} : Finset C₂)), Finset.sum_singleton]
      exact congrArg₂ (· + ·) (congrArg Units.val q.q_one) weight_g
    rw [beta_sq, G]
  calc
    _ = sqrtTwo⁻¹ * (1-I) * ((1+I)/2) := by
      have e : (1-I)*((1+I)/2)=1 := by linear_combination -I_sq / 2
      rw [mul_assoc,e,mul_one]
    _ = _ := by rw [← hs]; ring

/-- The crossing on the right pair acts through the Fourier change of splitting basis. -/
theorem second_splitting_matrix :
    splittingMatrix (ThreeRedBraid.second J bicharacter crossing) =
      (exp ((-(Real.pi:ℂ)/8)*I)/2) • !![1+I,1-I;1-I,1+I] := by
  change _ = ((beta:ℂ)/2) • _
  ext i j
  simp only [splittingMatrix, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    ThreeRedBraid.second_entry, recovered]
  change (sqrtTwo⁻¹ / (beta:ℂ)) * _ = _
  rw [half_sum]
  fin_cases i <;> fin_cases j <;>
    simp [parameters.toRefinement.q_one, weight_g] <;>
    linear_combination -(beta:ℂ)/2 * I_sq

private theorem action_on_tree (f : RedSites.B D 1) (c : C₂) :
    compQ D (IL D c) f =
      (endThreeEquiv J bicharacter H f 1 c) • IL D 1 +
      (endThreeEquiv J bicharacter H f g c) • IL D g := by
  classical
  let E := endThreeEquiv J bicharacter H
  have expansion : f = ∑ a : C₂, ∑ b : C₂,
        (E f a b) • matrixUnit J bicharacter (τ := sqrtTwo⁻¹) a b := by
    apply E.injective
    ext i j
    change _ = endThreeEquiv J bicharacter H _ i j
    simp only [map_sum, map_smul, endThreeEquiv_matrixUnit, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.stdBasisMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have entry (a b : C₂) : compQ D (IL D c) (matrixUnit J bicharacter a b) =
      if c=b then IL D a else 0 := by
    rw [matrixUnit, ← compQ_assoc, cancelL]
    split <;> simp
  calc
    _ = ∑ a : C₂, (E f a c) • IL D a := by
      conv_lhs => rw [expansion]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single c]
      · exact congrArg ((E f a c) • ·) ((entry a c).trans (if_pos rfl))
      · intro b _ hb
        exact (congrArg ((E f a b) • ·) ((entry a b).trans (if_neg (Ne.symm hb)))).trans
          (smul_zero _)
      · simp
    _ = _ := by
      rw [show (Finset.univ : Finset C₂) = {1,g} by decide, Finset.sum_insert (by decide : (1:C₂) ∉ ({g} : Finset C₂)), Finset.sum_singleton]

local notation "B₂" => ThreeRedBraid.second J bicharacter crossing

/-- The last display of Example 8C.2 as an equality of splitting diagrams. -/
theorem second_on_unit_tree :
    compQ D (IL D 1) B₂  = ((beta:ℂ)/2) • ((1+I) • IL D 1 + (1-I) • IL D g) := by
  have hM := second_splitting_matrix
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hM
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hM
  change endThreeEquiv J bicharacter H B₂ 1 1 = (beta:ℂ)/2 * (1+I) at h₀
  change endThreeEquiv J bicharacter H B₂ g 1 = (beta:ℂ)/2 * (1-I) at h₁
  rw [action_on_tree, h₀, h₁, smul_add, smul_smul, smul_smul]

/-- In Example 8C.4 the pair of positive crossings exchanges the two
channels, with the common scalar β². -/
theorem second_square_on_tree (a : C₂) :
    compQ D (IL D a) (B₂ ^ 2) = (beta:ℂ)^2 • IL D (g*a) := by
  have characteristic (a : C₂) : bicharacter.value g a = bicharacter.value a a := by
    rcases cases_eq a with rfl | rfl
    · rw [bicharacter.value_symm g 1, bicharacter.value_one_left, bicharacter.value_one_left]
    · rfl
  have h := Braiding.placedRedCrossing_sq_eq_clock J bicharacter H crossing 1 1 g characteristic
  rw [recovered] at h
  rw [show B₂ ^ 2 = (beta:ℂ)^2 • RedSites.u D bicharacter 1 1 g from h, map_smul]
  congr 1
  have hs : RedSites.u D bicharacter 1 (Fin.last 1) g =
      tensorQ D (ofRaw D (.id red)) (∑ b, bicharacter.value g b • binaryProjector D b) := by
    exact RedSites.u_last D bicharacter 0 g
  rw [show (1:Fin 2) = Fin.last 1 by rfl, hs]
  exact (IL_right_fourier J bicharacter H g a).trans (by rw [show g⁻¹=g by decide])

/-- Four positive crossings restore either splitting channel with phase −i. -/
theorem second_fourth_on_tree (a : C₂) :
    compQ D (IL D a) (B₂ ^ 4) = (-I) • IL D a := by
  have h : B₂ ^ 4 = B₂^2 * B₂^2 := by rw [← pow_add]
  rw [h]
  change compQ D (IL D a) (compQ D (B₂^2) (B₂^2)) = _
  rw [← compQ_assoc]
  erw [second_square_on_tree a, map_smul, LinearMap.smul_apply, second_square_on_tree (g*a)]
  rw [smul_smul, ← pow_add, ← mul_assoc, g_mul_g, one_mul, beta_four]

end
end TYSemigroups.Examples.IsingClosure
