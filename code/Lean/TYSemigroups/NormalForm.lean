import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Normalized local recoupling coefficients

This file starts with the scalar equations in Table 1 of Section 4C. It uses
the two one-red rows and the four three-red rows to recover the coefficients
(Lemma 4C.2), and invertibility of the recoupling matrix to separate the group
labels (Proposition 4D.1). Deriving Table 1 from the categorical pentagons is
a separate step.
-/

namespace TYSemigroups

variable {G k : Type*} [Group G] [Field k]

/-- The six rows of Table 1 used in Lemma 4C.2. The matrix convention is
`T y x` for output channel `y` and input channel `x`. -/
structure RecouplingRows (χ d : G → G → kˣ) (T : Matrix G G k) : Prop where
  abmc (a b c : G) : χ (a * b) c = χ a c * χ b c
  ambc (a b c : G) : χ a (b * c) = χ a b * χ a c
  ammm (a x y : G) : T y (a⁻¹ * x) = (χ a y : k) * T y x
  mamm (a x y : G) : (d a x : k) * T (a * y) x = T y x
  mmam (a x y : G) : T y (x * a) * (d a y : k) = T y x
  mmma (a x y : G) : T (y * a⁻¹) x = (χ x a : k) * T y x

namespace RecouplingRows

variable {χ d : G → G → kˣ} {T : Matrix G G k} (h : RecouplingRows χ d T)
include h

@[simp] theorem one_left (a : G) : χ 1 a = 1 := by
  apply mul_left_cancel (a := χ 1 a)
  simpa only [one_mul, mul_one] using (h.abmc 1 1 a).symm

@[simp] theorem one_right (a : G) : χ a 1 = 1 := by
  apply mul_left_cancel (a := χ a 1)
  simpa only [one_mul, mul_one] using (h.ambc a 1 1).symm

/-- The bicharacter bundled as a monoid homomorphism in each variable. -/
def pairing : G →* (G →* kˣ) where
  toFun a := { toFun := χ a, map_one' := h.one_right a, map_mul' := h.ambc a }
  map_one' := MonoidHom.ext h.one_left
  map_mul' a b := MonoidHom.ext (h.abmc a b)

/-- All entries of the first column are the same scalar. -/
theorem firstColumn (y : G) : T y 1 = T 1 1 := by
  simpa [h.one_left] using (h.mmma y 1 y).symm

private theorem scale (x y : G) : (χ x y : k) * T y x = T 1 1 := by
  simpa only [inv_mul_cancel, h.firstColumn] using (h.ammm x x y).symm

/-- Formula (4C.3) with the canonical choice `τ = T 1 1`. -/
theorem entry (y x : G) : T y x = T 1 1 * (χ x y : k)⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq₀ (Units.ne_zero _)).mpr
  simpa only [mul_comm] using h.scale x y

private theorem firstRow (x : G) : T 1 x = T 1 1 := by
  simpa [h.one_right] using h.scale x 1

variable [Fintype G] [DecidableEq G]

theorem tau_ne_zero (hT : IsUnit T) : T 1 1 ≠ 0 := by
  intro hz
  apply hT.ne_zero
  apply Matrix.ext
  intro y x
  rw [h.entry y x, hz, zero_mul]
  rfl

private theorem entry_ne_zero (hT : IsUnit T) (y x : G) : T y x ≠ 0 := by
  rw [h.entry y x]
  exact mul_ne_zero (h.tau_ne_zero hT) (inv_ne_zero (Units.ne_zero _))

/-- Formula (4C.4), including both orientations of the bicharacter. -/
theorem mixedScalar (hT : IsUnit T) (a x : G) : d a x = χ x a ∧ d a x = χ a x := by
  constructor
  · apply Units.ext
    apply mul_right_cancel₀ (h.entry_ne_zero hT a x)
    calc
      (d a x : k) * T a x = T 1 x := by simpa only [mul_one] using h.mamm a x 1
      _ = T 1 1 := h.firstRow x
      _ = (χ x a : k) * T a x := (h.scale x a).symm
  · apply Units.ext
    apply mul_right_cancel₀ (h.entry_ne_zero hT x a)
    calc
      (d a x : k) * T x a = T x 1 := by
        simpa only [one_mul, mul_comm (T x a)] using h.mmam a 1 x
      _ = T 1 1 := h.firstColumn x
      _ = (χ a x : k) * T x a := (h.scale a x).symm

theorem symmetric (hT : IsUnit T) (a b : G) : χ a b = χ b a :=
  (h.mixedScalar hT a b).2.symm.trans (h.mixedScalar hT a b).1

/-- Lemma 4C.2, from the corresponding normalized pentagon rows. -/
theorem normalForm (hT : IsUnit T) :
    ∃ τ : k, τ ≠ 0 ∧ (∀ y x, T y x = τ * (χ x y : k)⁻¹) ∧
      (∀ a b, d a b = χ a b) ∧ (∀ a b, χ a b = χ b a) :=
  ⟨T 1 1, h.tau_ne_zero hT, h.entry, fun a b => (h.mixedScalar hT a b).2, h.symmetric hT⟩

/-- Distinct first arguments give distinct characters by invertibility of T
(Proposition 4D.1). -/
theorem separates (hT : IsUnit T) {a b : G} (hab : ∀ y, χ a y = χ b y) : a = b := by
  have hs : (Pi.single a 1 : G → k) = Pi.single b 1 := by
    apply Matrix.mulVec_injective_of_isUnit hT
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    funext y
    change T y a = T y b
    rw [h.entry y a, h.entry y b, hab y]
  by_contra hne
  have eq := congrFun hs a
  simp [Pi.single_apply, hne, Ne.symm hne] at eq

/-- Proposition 4D.1. The original group multiplication is commutative. -/
theorem mul_comm_of_invertible (hT : IsUnit T) (a b : G) : a * b = b * a := by
  apply h.separates hT
  intro y
  rw [h.abmc, h.abmc, mul_comm]

end RecouplingRows
end TYSemigroups
