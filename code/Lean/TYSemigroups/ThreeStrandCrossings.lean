import TYSemigroups.RedCrossingSquare
import TYSemigroups.ThreeRedAlgebra
import TYSemigroups.BraidedFourierKernel

/-! Proposition 8C.1. Evaluate the two placements of the actual positive red
crossing in the left splitting-tree basis. The row is the target and the
column is the source. Products of diagrams act from right to left. -/

namespace TYSemigroups.Diagram.ThreeRedBraid

open RedSites ThreeRedTrees Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [fs : Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "p" => parametersOfDiagram I χ H c

/-- Cross the left pair of red strands. -/
noncomputable def first : B D 1 := place D 1 0 (redCrossing I χ c)

/-- Cross the right pair of red strands. -/
noncomputable def second : B D 1 := place D 1 1 (redCrossing I χ c)

variable [DecidableEq A]
local notation "E" => endThreeEquiv I χ H
local notation "F" => χ.fourier τ

omit [CommGroup A] in
private theorem diagonal_expansion (f : A → k) :
    (∑ a, f a • ThreeRed.leftProjector (A := A) k a) = Matrix.diagonal f := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [ThreeRed.leftProjector, Matrix.stdBasisMatrix, Matrix.sum_apply, smul_ite]
  · have never (a : A) : ¬ (a = i ∧ a = j) := fun e => h (e.1.symm.trans e.2)
    simp [ThreeRed.leftProjector, Matrix.stdBasisMatrix, Matrix.sum_apply, never, h]

private theorem image_left_projector (a : A) :
    E (place D 1 0 (binary D a)) = ThreeRed.leftProjector k a := by
  change E (place D (0+1) (0 : Fin 1).castSucc (binary D a)) = _
  rw [place_castSucc, place_zero]
  change E (tensorQ D (binaryProjector D a) (ofRaw D (Raw.id red))) = _
  rw [← left_pair_projector]
  exact endThreeEquiv_matrixUnit I χ H a a

private theorem image_right_projector (a : A) :
    E (place D 1 1 (binary D a)) = ThreeRed.rightProjector χ τ a := by
  change E (place D (0+1) (Fin.last 1) (binary D a)) = _
  rw [place_last]
  change E (tensorQ D (ofRaw D (Raw.id red)) (binaryProjector D a)) = _
  rw [← right_pair_projector]
  exact evaluate_rightProjector I χ H a

/-- In the left tree basis the first crossing is the diagonal matrix R. -/
theorem first_matrix : E (first I χ c) =
    Matrix.diagonal (fun a : A => ((p).β : k) / ((p).q a : k)) := by
  rw [first, redCrossing_eq_sum I χ H c]
  simp only [map_sum, map_smul, image_left_projector I χ H]
  exact diagonal_expansion _

/-- In the same basis the second crossing is F⁻¹RF, with the inverse
Fourier matrix acting on the output. -/
theorem second_matrix : E (second I χ c) =
    χ.inverseFourier τ * Matrix.diagonal (fun a : A => ((p).β : k) / ((p).q a : k)) * F := by
  rw [second, redCrossing_eq_sum I χ H c]
  simp only [map_sum, map_smul, image_right_projector I χ H]
  rw [← diagonal_expansion]
  simp only [ThreeRed.rightProjector, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Entry of the second actual crossing from source channel b to target a. -/
theorem second_entry (a b : A) :
    E (second I χ c) a b = (τ / ((p).β : k)) * ((p).q (a*b) : k) := by
  rw [second_matrix]
  exact χ.conjugated_crossing_entry H (p) (exponent_two_of_braiding I χ H c) a b

/-- The first three-crossing word is β times the actual change-of-tree matrix. -/
theorem first_second_first_matrix :
    E (first I χ c * second I χ c * first I χ c) = ((p).β : k) • F := by
  simp only [map_mul, first_matrix I χ H c]
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, second_entry, Matrix.smul_apply,
    χ.fourier_apply, TYBicharacter.value_self_inverse (exponent_two_of_braiding I χ H c),
    χ.value_symm b a, (p).twist, Units.val_mul, Units.val_mul]
  change _ / _ * (τ / _ * (_ * _ * χ.value a b)) * (_ / _) = _ * _
  field_simp
  ring

include H fs in
/-- Equality of the two three-crossing words in the presented diagram
endomorphism algebra. -/
theorem braid_relation :
    first I χ c * second I χ c * first I χ c =
      second I χ c * first I χ c * second I χ c := by
  classical
  apply (E).injective
  have hF := χ.inverseFourier_eq_fourier (τ := τ) (exponent_two_of_braiding I χ H c)
  have ff : F * F = 1 := hF ▸ χ.inverseFourier_mul_fourier H
  have conjugate : E (second I χ c) = F * E (first I χ c) * F := by
    rw [second_matrix, first_matrix, hF]
  let L := E (first I χ c)
  let M := E (second I χ c)
  have triple : L * M * L = ((p).β : k) • F := by
    simpa only [map_mul] using first_second_first_matrix I χ H c
  rw [first_second_first_matrix, map_mul, map_mul]
  change ((p).β : k) • F = M * L * M
  calc
    _ = F * (((p).β : k) • F) * F := by rw [Matrix.mul_smul, ff, Matrix.smul_mul, one_mul]
    _ = F * (L * M * L) * F := by rw [triple]
    _ = M * L * M := by
      change F * (L * E (second I χ c) * L) * F = E (second I χ c) * L * E (second I χ c)
      rw [conjugate]
      simp only [L, mul_assoc]

/-- Both braid words have coefficient τ β χ(a,b) in target row a,
source column b of the splitting-tree basis. -/
theorem common_entry (a b : A) :
    E (first I χ c * second I χ c * first I χ c) a b = τ * ((p).β : k) * χ.value a b ∧
    E (second I χ c * first I χ c * second I χ c) a b = τ * ((p).β : k) * χ.value a b := by
  rw [← braid_relation I χ H c, first_second_first_matrix]
  simp only [Matrix.smul_apply, χ.fourier_apply, smul_eq_mul,
    TYBicharacter.value_self_inverse (exponent_two_of_braiding I χ H c),
    χ.value_symm b a, and_self]
  ring


/-- The common resolution in the actual diagram quotient is the sum of left
tree pairs with the calculated coefficients. This version can rewrite a braid
word before applying any evaluation functor. -/
theorem common_tree_expansion :
    first I χ c * second I χ c * first I χ c =
      ∑ a : A, ∑ b : A, (τ * ((p).β : k) * χ.value a b) • matrixUnit I χ a b := by
  apply (E).injective
  ext a b
  rw [(common_entry I χ H c a b).1]
  simp only [map_sum, map_smul, endThreeEquiv_matrixUnit, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.stdBasisMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

end TYSemigroups.Diagram.ThreeRedBraid
