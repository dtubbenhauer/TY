import Mathlib.Algebra.Module.BigOperators
import TYSemigroups.ThreeRedTrees
import TYSemigroups.GlobalRecoupling

/-!
# Three-red channel projectors in the diagram quotient

Proposition 6A.4 is an equality of diagrams before any evaluation. The
three-red fusion relation determines one overlap; Fourier inversion gives
the opposite overlap. Their product leaves a left tree pair.
-/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A] [DecidableEq A]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)

local notation "D" => globalRelations I χ τ
local infixr:80 " ≫ₚ " => compQ D

omit [DecidableEq A] in
/-- The class of the imposed (5B.5) fusion relation. -/
theorem change_left_fusion (a : A) :
    PL D a = ∑ b, χ.inverseFourier τ a b • PR D b := by
  let q := (relationSpace D (triple (S := S)) (red (S := S))).mkQ
  change q (atom k (leftFusion I none none none (some (I.incl a)) none)) =
    ∑ b, χ.inverseFourier τ a b • q (atom k (rightFusion I none none none (some (I.incl b)) none))
  simp_rw [← q.map_smul]
  rw [← map_sum]
  exact recoupling_eq I χ τ (.mmm a)

variable {τ}

/-- The reverse change is deduced by multiplying by F. -/
theorem change_right_fusion (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (b : A) :
    PR D b = ∑ a, χ.fourier τ b a • PL D a := by
  simp_rw [change_left_fusion I χ τ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply]
  rw [χ.fourier_mul_inverseFourier hτ]
  simp [Matrix.one_apply, ite_smul]

/-- The right inclusion followed by the left projection contributes F⁻¹. -/
theorem overlap_right_left (a b : A) :
    (IR D b ≫ₚ PL D a) = χ.inverseFourier τ a b • ofRaw D (Raw.id (red (S := S))) := by
  rw [change_left_fusion I χ τ]
  simp only [map_sum, map_smul, cancelR]
  simp [smul_ite]

/-- The left inclusion followed by the right projection contributes F. -/
theorem overlap_left_right (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (b c : A) :
    (IL D c ≫ₚ PR D b) = χ.fourier τ b c • ofRaw D (Raw.id (red (S := S))) := by
  rw [change_right_fusion I χ hτ]
  simp only [map_sum, map_smul, cancelL]
  simp [smul_ite]

/-- The tree pair with source channel c and target channel a. -/
noncomputable def matrixUnit (a c : A) : Hom D (triple (S := S)) triple := PL D c ≫ₚ IL D a

/-- Resolve the first two red strands through a and return. -/
noncomputable def leftProjector (a : A) : Hom D (triple (S := S)) triple := PL D a ≫ₚ IL D a

/-- Resolve the last two red strands through b and return. -/
noncomputable def rightProjector (b : A) : Hom D (triple (S := S)) triple := PR D b ≫ₚ IR D b

/-- Equation (6A.5) in the presented category. With categorical composition
the first projector encountered is L_c and the last is L_a. -/
theorem triple_projector (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (a b c : A) :
    (leftProjector I χ (τ := τ) c ≫ₚ rightProjector I χ (τ := τ) b ≫ₚ
      leftProjector I χ (τ := τ) a) =
      (χ.value (a * c⁻¹) b / (Fintype.card A : k)) • matrixUnit I χ (τ := τ) a c := by
  unfold leftProjector rightProjector matrixUnit
  simp only [compQ_assoc]
  rw [← compQ_assoc D (IR D b) (PL D a), overlap_right_left I χ a b]
  simp only [map_smul, LinearMap.smul_apply, compQ_id_left]
  rw [← compQ_assoc D (IL D c) (PR D b), overlap_left_right I χ hτ b c]
  simp only [map_smul, LinearMap.smul_apply, compQ_id_left, smul_smul]
  congr 1
  have hN : (Fintype.card A : k) ≠ 0 := by
    intro h
    simp [h] at hτ
  have hpow : τ ^ 2 = (Fintype.card A : k)⁻¹ := by
    calc
      τ ^ 2 = (Fintype.card A : k)⁻¹ * ((Fintype.card A : k) * τ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
      _ = _ := by rw [hτ, mul_one]
  rw [TYBicharacter.inverseFourier, χ.fourier_apply, χ.value_mul_left, χ.value_inv_left,
    div_eq_mul_inv, ← hpow, pow_two]
  ac_rfl

/-- Diagonal-channel sandwich, the first identity of (6A.6). -/
theorem repeated_projector (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (a b : A) :
    (leftProjector I χ (τ := τ) a ≫ₚ rightProjector I χ (τ := τ) b ≫ₚ
      leftProjector I χ (τ := τ) a) = (Fintype.card A : k)⁻¹ • leftProjector I χ (τ := τ) a := by
  rw [triple_projector I χ hτ]
  simp [matrixUnit, leftProjector]

/-- Taking the middle channel to be the ideal identity recovers every
tree pair in the quotient, as in the second identity of (6A.6). -/
theorem recover_matrixUnit (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (a c : A) :
    (Fintype.card A : k) • (leftProjector I χ (τ := τ) c ≫ₚ
      rightProjector I χ (τ := τ) 1 ≫ₚ leftProjector I χ (τ := τ) a) =
      matrixUnit I χ (τ := τ) a c := by
  have hN : (Fintype.card A : k) ≠ 0 := by
    intro h
    simp [h] at hτ
  rw [triple_projector I χ hτ, χ.value_symm _ 1, χ.value_one_left, one_div,
    smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- The actual left-comb tree pairs obey the matrix unit multiplication law.
Their spanning property is proved in `matrixUnits_span` in the module `ThreeRedAlgebra`. -/
theorem matrixUnit_comp (a b c d : A) :
    (matrixUnit I χ (τ := τ) c d ≫ₚ matrixUnit I χ (τ := τ) a b) =
      if c = b then matrixUnit I χ (τ := τ) a d else 0 := by
  unfold matrixUnit
  simp only [compQ_assoc]
  rw [← compQ_assoc D (IL D c) (PL D b), cancelL]
  split <;> simp

end TYSemigroups.Diagram.ThreeRedTrees
