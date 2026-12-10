import TYSemigroups.LocalFourier
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Channel projectors on three red strands

In left-comb coordinates the left projectors are diagonal. Conjugation by
the change-of-basis matrix transports the right projectors to those coordinates.
Proposition 6A.4 is proved here in the resulting matrix algebra. The corresponding identity in the diagram quotient is proved in
`ThreeRedDiagrams`.
-/

namespace TYSemigroups.ThreeRed

variable {A k : Type*} [CommGroup A] [Field k] [Fintype A] [DecidableEq A]

/-- The left projector selects the summand indexed by `a`. -/
def leftProjector (k : Type*) [Field k] (a : A) : Matrix A A k :=
  Matrix.stdBasisMatrix a a 1

/-- The right projector written in left-comb coordinates, in the order F⁻¹ L F. -/
def rightProjector (χ : TYBicharacter A k) (τ : k) (b : A) : Matrix A A k :=
  χ.inverseFourier τ * leftProjector k b * χ.fourier τ

variable (χ : TYBicharacter A k) {τ : k}

omit [CommGroup A] [DecidableEq A] in
private theorem tau_sq_eq_inv (hτ : (Fintype.card A : k) * τ^2 = 1) :
    τ^2 = (Fintype.card A : k)⁻¹ := by
  have hN : (Fintype.card A : k) ≠ 0 := by
    intro h
    simp [h] at hτ
  calc
    τ^2 = (Fintype.card A : k)⁻¹ * ((Fintype.card A : k) * τ^2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
    _ = _ := by rw [hτ, mul_one]

/-- The two Fourier overlaps in (6A.7). The first is an inverse-Fourier entry
and the second is a forward-Fourier entry. -/
theorem rightProjector_apply (hτ : (Fintype.card A : k) * τ^2 = 1) (b a c : A) :
    rightProjector χ τ b a c = χ.value (a * c⁻¹) b / (Fintype.card A : k) := by
  rw [rightProjector, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [leftProjector, Matrix.StdBasisMatrix.mul_right_apply_same, mul_one,
      χ.fourier_apply, TYBicharacter.inverseFourier, χ.value_mul_left, χ.value_inv_left,
      div_eq_mul_inv, ← tau_sq_eq_inv hτ, pow_two]
    ac_rfl
  · intro i _ hi
    rw [leftProjector, Matrix.StdBasisMatrix.mul_right_apply_of_ne _ _ _ _ _ hi, zero_mul]
  · simp

/-- Equation (6A.5), with `a` the row and `c` the column of the matrix unit. -/
theorem triple_projector (hτ : (Fintype.card A : k) * τ^2 = 1) (a b c : A) :
    leftProjector k a * rightProjector χ τ b * leftProjector k c =
      (χ.value (a * c⁻¹) b / (Fintype.card A : k)) • Matrix.stdBasisMatrix a c (1 : k) := by
  simp [leftProjector, rightProjector_apply χ hτ]

/-- The equal-outer-channel specialization in (6A.6). -/
theorem repeated_projector (hτ : (Fintype.card A : k) * τ^2 = 1) (a b : A) :
    leftProjector k a * rightProjector χ τ b * leftProjector k a =
      (Fintype.card A : k)⁻¹ • leftProjector k a := by
  rw [triple_projector χ hτ]
  simp [leftProjector]

/-- Taking the identity for the middle channel recovers an arbitrary matrix unit. -/
theorem recover_matrixUnit (hτ : (Fintype.card A : k) * τ^2 = 1) (a c : A) :
    (Fintype.card A : k) • (leftProjector k a * rightProjector χ τ 1 * leftProjector k c) =
      Matrix.stdBasisMatrix a c (1 : k) := by
  have hN : (Fintype.card A : k) ≠ 0 := by
    intro h
    simp [h] at hτ
  rw [triple_projector χ hτ, χ.value_symm _ 1, χ.value_one_left, one_div,
    smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- Even the single right projector at the identity, together with all left
projectors, generates the entire matrix algebra. -/
theorem matrixAlgebra_generated (hτ : (Fintype.card A : k) * τ^2 = 1) :
    Algebra.adjoin k (Set.range (leftProjector (A := A) k) ∪ {rightProjector χ τ 1}) = ⊤ := by
  let B := Algebra.adjoin k (Set.range (leftProjector (A := A) k) ∪ {rightProjector χ τ 1})
  have hL (a : A) : leftProjector k a ∈ B := Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  have hR : rightProjector χ τ 1 ∈ B := Algebra.subset_adjoin (Or.inr rfl)
  apply top_unique
  intro M hM
  clear hM
  change M ∈ B
  induction M using Matrix.induction_on' with
  | h_zero => exact B.zero_mem
  | h_add x y hx hy => exact B.add_mem hx hy
  | h_std_basis a c d =>
    have hE : Matrix.stdBasisMatrix a c (1 : k) ∈ B := by
      rw [← recover_matrixUnit χ hτ]
      exact B.smul_mem (B.mul_mem (B.mul_mem (hL a) hR) (hL c)) _
    simpa using B.smul_mem hE d

end TYSemigroups.ThreeRed
