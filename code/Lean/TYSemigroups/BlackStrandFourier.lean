import TYSemigroups.BraidingGauss
import TYSemigroups.RedPresentation

/-! Fourier coefficients of a red crossing with a shifted intermediate channel.
The scalar calculation works over the field of definition. The spectral calculus
uses the binary fusion projectors themselves in the presented diagram algebra. -/

namespace TYSemigroups.Diagram.BlackStrand

open RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k]

/-- In a braided datum the character is self-inverse, so the ratio of the
unshifted and shifted refinements has the indicated positive Fourier sign. -/
theorem shifted_ratio {χ : TYBicharacter A k} [Fintype A] {τ : k}
    (p : χ.BraidingParameters τ) (ha : ∀ a : A, a * a = 1) (x t : A) :
    (p.q x : k) * ((p.q t : k) / (p.q (t * x) : k)) = χ.value x t := by
  calc
    _ = (χ.value t x)⁻¹ := by
      rw [p.twist]
      simp only [Units.val_mul, TYBicharacter.value]
      field_simp
      ring
    _ = χ.value x t :=
      (TYBicharacter.value_self_inverse ha t x).trans (χ.value_symm t x)

/-- Evaluate the ratio of the two actual red-channel weights β/q. Both
the choice of β and the intermediate normalization cancel. -/
theorem red_ratio {χ : TYBicharacter A k} [Fintype A] {τ : k}
    (p : χ.BraidingParameters τ) (ha : ∀ a : A, a * a = 1) (x t : A) :
    (p.q x : k) * (((p.β : k) / (p.q (t * x) : k)) / ((p.β : k) / (p.q t : k))) =
      χ.value x t := by
  calc
    _ = (p.q x : k) * ((p.q t : k) / (p.q (t * x) : k)) := by
      field_simp
      ring
    _ = _ := shifted_ratio p ha x t

variable [Fintype A] {I : GroupIdeal A S} (R : Relations I k)

/-- The two-red diagram acting by a prescribed weight on each fusion channel. -/
noncomputable def diagonal (f : A → k) : B R 0 := ∑ a, f a • binary R a

theorem diagonal_one : diagonal R (fun _ : A => (1 : k)) = 1 := by
  simpa only [diagonal, one_smul, binary] using ThreeRedTrees.binary_complete R

theorem diagonal_smul (r : k) (f : A → k) :
    r • diagonal R f = diagonal R (fun a => r * f a) := by
  simp only [diagonal, Finset.smul_sum, smul_smul]

/-- Orthogonality of the actual projectors implements pointwise multiplication. -/
theorem diagonal_mul (f g : A → k) :
    diagonal R f * diagonal R g = diagonal R (fun a => f a * g a) := by
  classical
  simp only [diagonal, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, binary_mul,
    smul_ite, smul_zero]
  simp

theorem diagonal_clock (χ : TYBicharacter A k) (x : A) :
    diagonal R (χ.value x) = u R χ 0 0 x := rfl

/-- The normalized spectral ratio computes the existing two-red Fourier diagram. -/
theorem diagonal_ratio_eq_u {χ : TYBicharacter A k} {τ : k}
    (p : χ.BraidingParameters τ) (ha : ∀ a : A, a * a = 1) (x : A) :
    (p.q x : k) • diagonal R (fun t =>
      ((p.β : k) / (p.q (t * x) : k)) / ((p.β : k) / (p.q t : k))) =
        u R χ 0 0 x := by
  rw [diagonal_smul, ← diagonal_clock]
  exact congrArg (diagonal R) (funext (red_ratio p ha x))

/-- A binary Fourier diagram determines its label. This uses independence of
the ordered basis of the actual quotient, including when the group ideal is proper. -/
theorem binary_clock_injective [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} (H : (Fintype.card A : k) * τ ^ 2 = 1) :
    Function.Injective (u (globalRelations I χ τ) χ 0 0) := by
  intro x y hxy
  have heq : orderedBasis I χ H 0 (fun _ => x) = orderedBasis I χ H 0 (fun _ => y) := by
    simpa only [orderedBasis_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one] using hxy
  exact congrFun ((orderedBasis I χ H 0).injective heq) 0

end TYSemigroups.Diagram.BlackStrand
