import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Mul

/-!
# The local Fourier matrix

Lemma 4E.1 of Cao and Tubbenhauer. The rows and columns are indexed by
the finite abelian group of channels. All sums and the normalization
are in the ground field, which can have positive characteristic.
-/

namespace TYSemigroups

/-- The bicharacter part of a local TY datum. Nondegeneracy is stated as
triviality of the left radical, which suffices by symmetry. -/
structure TYBicharacter (A k : Type*) [CommGroup A] [Field k] where
  pairing : A →* (A →* kˣ)
  symmetric (a b : A) : pairing a b = pairing b a
  nondegenerate (a : A) : a ≠ 1 → ∃ b, pairing a b ≠ 1

namespace TYBicharacter

variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)

/-- The field value of the units-valued bicharacter. -/
def value (a b : A) : k := χ.pairing a b

theorem value_symm (a b : A) : χ.value a b = χ.value b a :=
  congrArg Units.val (χ.symmetric a b)

@[simp] theorem value_one_left (b : A) : χ.value 1 b = 1 := by
  simp [value]

theorem value_mul_left (a c b : A) :
    χ.value (a * c) b = χ.value a b * χ.value c b := by
  simp [value]

theorem value_mul_right (a b c : A) :
    χ.value a (b * c) = χ.value a b * χ.value a c := by
  simp [value]

theorem value_inv_left (a b : A) : χ.value a⁻¹ b = (χ.value a b)⁻¹ := by
  simp [value]

/-- The three-red reassociator. The index order is row then column. -/
def fourier (τ : k) : Matrix A A k := fun b a => τ * χ.value b⁻¹ a

/-- The proposed inverse, whose two products with the reassociator are proved below. -/
def inverseFourier (τ : k) : Matrix A A k := fun a b => τ * χ.value a b

theorem fourier_apply (τ : k) (b a : A) :
    χ.fourier τ b a = τ * (χ.value a b)⁻¹ := by
  rw [fourier, χ.value_inv_left, χ.value_symm b a]

private theorem fourier_column (τ : k) (b a : A) :
    χ.fourier τ b a = τ * χ.value a⁻¹ b := by
  rw [χ.fourier_apply, χ.value_inv_left]

private theorem inverseFourier_column (τ : k) (b a : A) :
    χ.inverseFourier τ b a = τ * χ.value a b := by
  rw [inverseFourier, χ.value_symm b a]

variable [Fintype A] [DecidableEq A]

/-- The sum of a row of the character table in the given characteristic. -/
theorem character_sum (a : A) :
    ∑ b, χ.value a b = if a = 1 then (Fintype.card A : k) else 0 := by
  by_cases ha : a = 1
  · simp [ha]
  rw [if_neg ha]
  obtain ⟨z, hz⟩ := χ.nondegenerate a ha
  have hz' : χ.value a z ≠ 1 := fun h => hz (Units.ext h)
  apply eq_zero_of_mul_eq_self_left hz'
  have shift : ∑ b, χ.value a (z * b) = ∑ b, χ.value a b :=
    (Group.mulLeft_bijective z).sum_comp (χ.value a)
  simpa only [χ.value_mul_right, Finset.mul_sum] using shift

/-- Equation (4E.2). -/
theorem orthogonality (a c : A) :
    ∑ b, χ.value (a * c⁻¹) b = if a = c then (Fintype.card A : k) else 0 := by
  simpa only [mul_inv_eq_one] using χ.character_sum (a * c⁻¹)

private theorem row_product {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (a c : A) :
    ∑ b, (τ * χ.value a b) * (τ * χ.value c b) =
      if a * c = 1 then 1 else 0 := by
  calc
    _ = τ ^ 2 * ∑ b, χ.value (a * c) b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [χ.value_mul_left, pow_two]
      ac_rfl
    _ = _ := by
      rw [χ.character_sum]
      split
      · exact (mul_comm _ _).trans hτ
      · exact mul_zero _

theorem fourier_mul_inverseFourier {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    χ.fourier τ * χ.inverseFourier τ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [χ.inverseFourier_column τ _ j, fourier]
  simpa only [inv_mul_eq_one] using χ.row_product hτ i⁻¹ j

theorem inverseFourier_mul_fourier {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    χ.inverseFourier τ * χ.fourier τ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [χ.fourier_column τ _ j, inverseFourier]
  simpa only [mul_inv_eq_one] using χ.row_product hτ i j⁻¹

/-- The permutation matrix for inversion on the group of channels. -/
def inversionMatrix (A k : Type*) [Group A] [DecidableEq A] [Field k] : Matrix A A k :=
  fun i j => if i = j⁻¹ then 1 else 0

theorem fourier_sq {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    χ.fourier τ ^ 2 = inversionMatrix A k := by
  ext i j
  rw [pow_two, Matrix.mul_apply]
  change (∑ b, χ.fourier τ i b * χ.fourier τ b j) = if i = j⁻¹ then 1 else 0
  simp_rw [χ.fourier_column τ _ j]
  simpa only [fourier, inv_mul_eq_one] using χ.row_product hτ i⁻¹ j⁻¹

theorem fourier_pow_four {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    χ.fourier τ ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, χ.fourier_sq hτ, pow_two]
  ext i j
  simp [Matrix.mul_apply, inversionMatrix, Matrix.one_apply, mul_ite]

end TYBicharacter
end TYSemigroups
