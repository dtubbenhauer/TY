import TYSemigroups.Examples.IsingPhaseTable
import TYSemigroups.ComplexOrderTwo
import TYSemigroups.ThreeRedEvaluation
import TYSemigroups.ThreeRedSplitting
import TYSemigroups.ErasedMonoidalExample
import TYSemigroups.SimpleFusionResolution
import Mathlib.Data.Matrix.Notation

/-! Examples 5B.9 and 6A.8. The two trivalent resolutions of a triple have
Fourier matrix the signed Hadamard matrix. All products start in the
presented diagram quotient; their matrices use target rows and source columns. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Examples.TwoMonoidRecouplings
open ComplexOrderTwo Diagram Diagram.ThreeRedTrees
open IsingPhaseTable (Polarity tau normalized)

abbrev J := GroupIdeal.whole C₂
variable (ν : Polarity)
local notation "D" => globalRelations J bicharacter (tau ν)
local notation "L" => leftProjector J bicharacter (τ := tau ν)
local notation "R" => rightProjector J bicharacter (τ := tau ν)
local notation "M" => matrixUnit J bicharacter (τ := tau ν)
local notation "H" => normalized ν

private theorem value_one_right (a : C₂) : bicharacter.value a 1 = 1 := by
  rw [bicharacter.value_symm, bicharacter.value_one_left]

private theorem sum_two {K : Type*} [AddCommMonoid K] (f : C₂ → K) :
    ∑ a, f a = f 1 + f g := data.sum_eq_pair f

/-- The two actual fusion projectors exhaust the identity of mm. -/
theorem resolve_pair : RedSites.binary D 1 + RedSites.binary D g = 1 := by
  simpa only [sum_two] using binary_complete D

/-- The two splitting rows of (5B.10), for either sign of τ. -/
theorem splitting_rows :
    IL D 1 = tau ν • (IR D 1 + IR D g) ∧
    IL D g = tau ν • (IR D 1 - IR D g) := by
  constructor <;>
    rw [change_left_splitting J bicharacter H, sum_two] <;>
    simp [TYBicharacter.fourier_apply, value_one_right, smul_add, smul_sub, sub_eq_add_neg]

/-- The reflected splitting rows and the third, fusion drawing in Example 5B.9. -/
theorem reflected_rows :
    IR D 1 = tau ν • (IL D 1 + IL D g) ∧
    IR D g = tau ν • (IL D 1 - IL D g) ∧
    PL D g = tau ν • (PR D 1 - PR D g) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [change_right_splitting J bicharacter, sum_two]
    simp [TYBicharacter.inverseFourier, value_one_right, smul_add]
  · rw [change_right_splitting J bicharacter, sum_two]
    simp [TYBicharacter.inverseFourier, smul_sub, sub_eq_add_neg]
  · rw [change_left_fusion J bicharacter, sum_two]
    simp [TYBicharacter.inverseFourier, value_one_right, smul_sub, sub_eq_add_neg]

/-- The mixed g,m,g fusion has the negative sign from χ(g,g). -/
theorem mixed_gmg :
    ofRaw D (leftFusion J (some g) none (some g) none none) =
      -(ofRaw D (rightFusion J (some g) none (some g) none none)) := by
  have h := recoupling_eq J bicharacter (tau ν) (.bmb g g)
  have hr : J.retraction g = g := J.retraction_incl g
  rw [hr, value_g_g, inv_neg, inv_one] at h
  change ofRaw D (leftFusion J (some g) none (some g) none none) =
    (-1:ℂ) • ofRaw D (rightFusion J (some g) none (some g) none none) at h
  simpa only [neg_one_smul] using h

/-- On the two output channels of m,g,m the respective coefficients are
+1 and −1. -/
theorem mixed_mgm (a : C₂) :
    ofRaw D (leftFusion J none (some g) none none (some (J.incl a))) =
      (if a = 1 then (1:ℂ) else -1) •
        ofRaw D (rightFusion J none (some g) none none (some (J.incl a))) := by
  have h := recoupling_eq J bicharacter (tau ν) (.mbm g a)
  have hr : J.retraction g = g := J.retraction_incl g
  rw [hr] at h
  change ofRaw D (leftFusion J none (some g) none none (some (J.incl a))) =
    (bicharacter.value g a)⁻¹ • ofRaw D (rightFusion J none (some g) none none (some (J.incl a))) at h
  rcases cases_eq a with rfl | rfl
  · simpa only [if_pos rfl, value_one_right, inv_one] using h
  · simpa only [if_neg g_ne_one, value_g_g, inv_neg, inv_one] using h

theorem fourier_tables :
    (bicharacter.fourier (tau ν)).submatrix ![1,g] ![1,g] = tau ν • !![1,1;1,-1] ∧
    (bicharacter.inverseFourier (tau ν)).submatrix ![1,g] ![1,g] = tau ν • !![1,1;1,-1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, TYBicharacter.fourier_apply, TYBicharacter.inverseFourier,
      value_one_right]

/-- L₁ and R₁ are the images of the actual projectors in the left tree basis. -/
theorem projector_matrices :
    (evaluateMatrix J bicharacter H (L 1)).submatrix ![1,g] ![1,g] = !![1,0;0,0] ∧
    (evaluateMatrix J bicharacter H (R 1)).submatrix ![1,g] ![1,g] = (1/2:ℂ) • !![1,1;1,1] := by
  constructor
  · change (evaluateMatrix J bicharacter H (M 1 1)).submatrix _ _ = _
    rw [evaluate_matrixUnit]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, Matrix.stdBasisMatrix, g_ne_one, Ne.symm g_ne_one]
  · rw [evaluate_rightProjector]
    ext i j
    simp only [Matrix.submatrix_apply, ThreeRed.rightProjector_apply bicharacter H, value_one_right]
    fin_cases i <;> fin_cases j <;> norm_num [show Fintype.card C₂ = 2 by decide]

/-- Source z is encountered first in categorical composition. Every sandwich
has coefficient χ(xz,y)/2 since every label is self-inverse. -/
theorem sandwich (x y z : C₂) : compQ D (L z) (compQ D (R y) (L x)) =
    (bicharacter.value (x*z) y / 2) • M x z := by
  rw [triple_projector J bicharacter H, show z⁻¹=z from (by decide : ∀ z:C₂, z⁻¹=z) z,
    show Fintype.card C₂ = 2 by decide]
  norm_num

/-- Opposite signs in the two off-diagonal sandwiches. -/
theorem off_diagonal_sandwiches :
    compQ D (L 1) (compQ D (R 1) (L g)) = (1/2 : ℂ) • M g 1 ∧
    compQ D (L 1) (compQ D (R g) (L g)) = (-1/2 : ℂ) • M g 1 := by
  constructor <;> rw [sandwich] <;> simp [value_one_right]

/-- The nonzero off-diagonal tree pair squares to zero, whereas composing
with its transpose recovers L₁. -/
theorem off_diagonal_contractions :
    M g 1 ≠ 0 ∧ compQ D (M g 1) (M g 1) = 0 ∧ compQ D (M g 1) (M 1 g) = L 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrArg (fun f => evaluateMatrix J bicharacter H f g 1) h
    simp [evaluate_matrixUnit, Matrix.stdBasisMatrix] at e
  · rw [matrixUnit_comp, if_neg g_ne_one]
  · rw [matrixUnit_comp, if_pos rfl]
    rfl

namespace Idempotent
open Diagram.Example5E4
open scoped AdjoinedUnit
variable {k : Type*} [Field k] (τ : k) (hτ : τ^2=1)
local notation "χ" => Example5E4.bicharacter k
local notation "D₂" => globalRelations groupIdeal χ τ
local notation "N₂" => (Fintype.card A : k) * τ^2 = 1
include hτ in
private theorem norm : N₂ := by simpa only [A, Fintype.card_unique, Nat.cast_one, one_mul] using hτ
/-- The inclusion and projection at e give the entire red-square identity. -/
theorem resolve_local_pair : RedSites.binary D₂ (1:A) = 1 := by
  simpa only [Fintype.sum_subsingleton _ (1:A)] using binary_complete D₂

theorem fourier_scalar : (χ).fourier τ 1 1 = τ ∧ (χ).inverseFourier τ 1 1 = τ := by
  rw [TYBicharacter.fourier_apply, TYBicharacter.inverseFourier, (χ).value_one_left]
  simp

include hτ

/-- The one-channel reassociation on the proper ideal, in the same splitting
convention as (5B.10). Both source and target retain the local identity e. -/
theorem splitting_row : IL D₂ 1 = τ • IR D₂ 1 := by
  rw [change_left_splitting groupIdeal χ (norm τ hτ), Fintype.sum_subsingleton _ 1,
    TYBicharacter.fourier_apply, TYBicharacter.value_one_left, inv_one, mul_one]

/-- The actual red square is isomorphic to the nonempty e-strand of E₂ via
the unique fusion and splitting vertices. -/
noncomputable def redSquareLocal :
    letI := ErasedWord.additiveMonoidalCategory groupIdeal χ (norm τ hτ)
    ErasedWord.simpleSum groupIdeal χ (τ := τ) none ⊗ ErasedWord.simpleSum groupIdeal χ (τ := τ) none ≅
      ErasedWord.simpleSum groupIdeal χ (τ := τ) (some e) := by
  letI := ErasedWord.additiveMonoidalCategory groupIdeal χ (norm τ hτ)
  letI : Fact N₂ := ⟨norm τ hτ⟩
  let o := redChannels (I := groupIdeal) (1:A)
  letI : Subsingleton (outputs groupIdeal none none) := (redChannels (I := groupIdeal)).symm.injective.subsingleton
  exact {
    hom := ErasedWord.simpleFusionP groupIdeal χ none none o
    inv := ErasedWord.simpleFusionI groupIdeal χ none none o
    inv_hom_id := ErasedWord.simpleFusion_cancel groupIdeal χ none none o
    hom_inv_id := by simpa only [Fintype.sum_subsingleton _ o] using
      ErasedWord.simpleFusion_complete groupIdeal χ (τ := τ) none none }

end Idempotent
end TYSemigroups.Examples.TwoMonoidRecouplings
