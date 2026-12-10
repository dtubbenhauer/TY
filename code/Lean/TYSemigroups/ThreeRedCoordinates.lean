import TYSemigroups.ThreeRedDiagrams
import TYSemigroups.ThreeRedSign
import TYSemigroups.TreeBasis
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates internal to the presented category

For an endomorphism of the three-red word, its (i,j) entry is obtained by
inserting the left channel j below and projecting to channel i above.
The entries at this stage are endomorphisms of the single red word.
-/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A] [DecidableEq A]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ
local notation "EndRed" => Hom D (red (S := S)) red
local notation "EndThree" => Hom D (triple (S := S)) triple
local infixr:80 " ≫ₚ " => compQ D

/-- Column j is the source channel and row i is the target channel. -/
noncomputable def coefficients : EndThree →ₗ[k] Matrix A A EndRed where
  toFun f i j := IL D j ≫ₚ f ≫ₚ PL D i
  map_add' f g := by ext i j; simp
  map_smul' r f := by ext i j; simp

/-- Reconstruction by putting an endomorphism of the red strand between each tree pair. -/
noncomputable def fromCoefficients (M : Matrix A A EndRed) : EndThree :=
  ∑ j, ∑ i, PL D j ≫ₚ M i j ≫ₚ IL D i

omit [DecidableEq A] in
theorem fromCoefficients_coefficients (f : EndThree) :
    fromCoefficients I χ (coefficients I χ f) = f := by
  unfold fromCoefficients
  change (∑ j, ∑ i, PL D j ≫ₚ (IL D j ≫ₚ f ≫ₚ PL D i) ≫ₚ IL D i) = f
  calc
    _ = (∑ j, PL D j ≫ₚ IL D j) ≫ₚ f ≫ₚ (∑ i, PL D i ≫ₚ IL D i) := by
      simp only [map_sum, LinearMap.sum_apply, compQ_assoc]
      exact Finset.sum_comm
    _ = _ := by rw [completeL, compQ_id_right, compQ_id_left]

theorem coefficients_fromCoefficients (M : Matrix A A EndRed) :
    coefficients I χ (fromCoefficients I χ M) = M := by
  ext i j
  change (IL D j ≫ₚ (∑ b, ∑ a, PL D b ≫ₚ M a b ≫ₚ IL D a) ≫ₚ PL D i) = M i j
  simp only [map_sum, LinearMap.sum_apply, compQ_assoc, cancelL]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [← compQ_assoc, cancelL]
    · intro a _ h
      simp [h]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro a _
    rw [← compQ_assoc, cancelL, if_neg (Ne.symm hb)]
    simp
  · simp

/-- A concrete linear equivalence on the presented Hom-space, over its red
corner. This uses only cancellation and completeness in the quotient. -/
noncomputable def coordinateEquiv : EndThree ≃ₗ[k] Matrix A A EndRed :=
  { coefficients I χ with
    invFun := fromCoefficients I χ
    left_inv := fromCoefficients_coefficients I χ
    right_inv := coefficients_fromCoefficients I χ }

/-- The tree pair evaluates to the elementary matrix with the red identity
as its single entry. This statement does not assert that identity is nonzero. -/
theorem coefficients_matrixUnit (a c : A) :
    coefficients I χ (matrixUnit I χ (τ := τ) a c) =
      Matrix.stdBasisMatrix a c (ofRaw D (Raw.id red)) := by
  ext i j
  change (IL D j ≫ₚ (PL D c ≫ₚ IL D a) ≫ₚ PL D i) =
    if a = i ∧ c = j then ofRaw D (Raw.id red) else 0
  rw [compQ_assoc, cancelL, ← compQ_assoc, cancelL]
  by_cases h : a = i <;> by_cases hj : j = c <;> simp [h, hj, Ne.symm]

/-- A scalar linear functional normalized at the red identity reads the
matrix-unit images in the coefficient field. -/
noncomputable def scalarEntries (probe : EndRed →ₗ[k] k) : EndThree →ₗ[k] (A × A → k) where
  toFun f ij := probe (coefficients I χ f ij.1 ij.2)
  map_add' f g := by ext ij; simp
  map_smul' r f := by ext ij; simp

theorem scalarEntries_matrixUnits (probe : EndRed →ₗ[k] k) (hprobe : probe (ofRaw D (Raw.id red)) = 1) :
    TreeBasis.MatrixUnitImages (scalarEntries I χ probe)
      (fun p : A × A => matrixUnit I χ (τ := τ) p.1 p.2) := by
  apply TreeBasis.matrixUnitImages_iff.mpr
  rintro ⟨a,c⟩ ⟨i,j⟩
  change probe (coefficients I χ (matrixUnit I χ a c) i j) =
    if (i,j) = (a,c) then 1 else 0
  rw [coefficients_matrixUnit]
  by_cases hi : a = i <;> by_cases hj : c = j <;>
    simp [Matrix.stdBasisMatrix, hi, hj, Ne.symm, hprobe]

/-- For this block, independence of the presented tree pairs is equivalent to
survival of the identity of the single red word. The converse direction uses
a linear functional separating a nonzero vector in the red endomorphism space. -/
theorem matrixUnits_independent_iff :
    LinearIndependent k (fun p : A × A => matrixUnit I χ (τ := τ) p.1 p.2) ↔
      (ofRaw D (Raw.id red) : EndRed) ≠ 0 := by
  constructor
  · intro h he
    apply h.ne_zero (1,1)
    change (PL D 1 ≫ₚ IL D 1) = 0
    have hz : PL D 1 = 0 := by
      calc
        PL D 1 = PL D 1 ≫ₚ ofRaw D (Raw.id red) := (compQ_id_right _ _).symm
        _ = 0 := by rw [he, map_zero]
    simp [hz]
  · intro h
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual k EndRed, f (ofRaw D (Raw.id red)) ≠ 0 := by
      by_contra! bad
      exact h ((Module.forall_dual_apply_eq_zero_iff k _).mp bad)
    let l : Module.Dual k EndRed := (f (ofRaw D (Raw.id red)))⁻¹ • f
    have hl : l (ofRaw D (Raw.id red)) = 1 := by
      change (f (ofRaw D (Raw.id red)))⁻¹ * f (ofRaw D (Raw.id red)) = 1
      exact inv_mul_cancel₀ hf
    exact TreeBasis.linearIndependent (scalarEntries_matrixUnits I χ l hl)

/-- Executable sign specialization of (6A.5) in the actual quotient, for
target exponent 1, source exponent 0 and middle exponent 1. -/
theorem offDiagonal_diagram {S : Type*} [Semigroup S]
    (I : GroupIdeal ThreeRedSign.C₃ S) :
    let χ := ThreeRedSign.bicharacter
    let g := ThreeRedSign.g
    let R := globalRelations I χ (3 : ThreeRedSign.K)
    compQ R (leftProjector I χ (τ := 3) 1)
      (compQ R (rightProjector I χ g) (leftProjector I χ g)) = matrixUnit I χ g 1 := by
  dsimp only
  rw [triple_projector I ThreeRedSign.bicharacter ThreeRedSign.normalization,
    ThreeRedSign.offDiagonal_scalars.1, one_smul]

end TYSemigroups.Diagram.ThreeRedTrees
