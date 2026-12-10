import TYSemigroups.LocalFourier
import TYSemigroups.NormalForm
import Mathlib.Tactic.FieldSimp

/-!
# The scalar pentagons after normalization

Table 1 of §4C is a system of scalar equations in a chosen basis. Here the
three-red matrix is in Fourier form. We evaluate the four-red contraction
before assuming the normalization on the scalar, obtaining both directions
of the remaining condition in Proposition 4E.3.
-/

namespace TYSemigroups

/-- The ten non-tautological rows in Table 1. The other six input
patterns are identities in the normal basis. -/
structure NormalPentagonRows {G k : Type*} [Group G] [Field k] [Fintype G] [DecidableEq G]
    (χ d : G → G → kˣ) (T : Matrix G G k) : Prop extends RecouplingRows χ d T where
  ambm (a b x : G) : d b x = χ a b * d b (a⁻¹ * x)
  mabm (a b x : G) : d (a * b) x = d a x * d b x
  mamb (a b x : G) : d a x = d a (x * b⁻¹) * χ a b
  mmmm (a c x : G) : ∑ b, T c b * (d b x : k) * T b a = if a * c = x then 1 else 0

namespace TYBicharacter

open scoped BigOperators

variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)
variable [Fintype A] [DecidableEq A]

/-- The three-vertex route on four red strands at total output `x`.
Rows of `fourier` are target channels, columns are source channels. -/
theorem fourRed_coefficient (τ : k) (a c x : A) :
    ∑ b, χ.fourier τ c b * χ.value b x * χ.fourier τ b a =
      if a * c = x then (Fintype.card A : k) * τ ^ 2 else 0 := by
  calc
    _ = τ ^ 2 * ∑ b, χ.value ((a * c)⁻¹ * x) b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [χ.fourier_apply τ c b, χ.fourier_apply τ b a, χ.value_symm b c,
        χ.value_symm b x, χ.value_mul_left, χ.value_inv_left, χ.value_mul_left,
        mul_inv_rev, pow_two]
      ac_rfl
    _ = _ := by
      rw [χ.character_sum]
      simp only [inv_mul_eq_one]
      split <;> simp [mul_comm]

/-- The four-red row of Table 1 is equivalent to the scalar normalization. -/
theorem fourRed_iff (τ : k) :
    (∀ a c x : A, ∑ b, χ.fourier τ c b * χ.value b x * χ.fourier τ b a =
        if a * c = x then 1 else 0) ↔ (Fintype.card A : k) * τ ^ 2 = 1 := by
  constructor
  · intro h
    simpa only [χ.fourRed_coefficient, one_mul, if_true] using h 1 1 1
  · intro h a c x
    rw [χ.fourRed_coefficient, h]

/-- Proposition 4E.3 at the level of the scalar equations. The equivalence
between those equations and the categorical pentagon is Lemma 4C.1. -/
theorem normalPentagonRows_iff (τ : k) :
    NormalPentagonRows (fun a b => χ.pairing a b) (fun a b => χ.pairing a b)
      (χ.fourier τ) ↔ (Fintype.card A : k) * τ ^ 2 = 1 := by
  constructor
  · intro h
    exact (χ.fourRed_iff τ).mp h.mmmm
  · intro hτ
    have nz (a b : A) : χ.value a b ≠ 0 := Units.ne_zero _
    constructor
    · constructor
      · intro a b c
        simp
      · intro a b c
        simp
      · intro a x y
        change χ.fourier τ y (a⁻¹ * x) = χ.value a y * χ.fourier τ y x
        rw [χ.fourier_apply, χ.fourier_apply, χ.value_mul_left, χ.value_inv_left,
          mul_inv_rev, inv_inv]
        ac_rfl
      · intro a x y
        change χ.value a x * χ.fourier τ (a * y) x = χ.fourier τ y x
        rw [χ.fourier_apply, χ.fourier_apply, χ.value_mul_right, χ.value_symm a x]
        field_simp [nz]
        ac_rfl
      · intro a x y
        change χ.fourier τ y (x * a) * χ.value a y = χ.fourier τ y x
        rw [χ.fourier_apply, χ.fourier_apply, χ.value_mul_left]
        field_simp [nz]
        ac_rfl
      · intro a x y
        change χ.fourier τ (y * a⁻¹) x = χ.value x a * χ.fourier τ y x
        rw [χ.fourier_apply, χ.fourier_apply, χ.value_mul_right,
          χ.value_symm x a⁻¹, χ.value_inv_left, χ.value_symm a x, mul_inv_rev, inv_inv]
        ac_rfl
    · intro a b x
      rw [χ.symmetric a b]
      simp
    · intro a b x
      simp
    · intro a b x
      simp
    · exact (χ.fourRed_iff τ).mpr hτ

/-- The Fourier reassociator is a unit in the full matrix ring. -/
theorem fourier_isUnit {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1) :
    IsUnit (χ.fourier τ) :=
  ⟨⟨χ.fourier τ, χ.inverseFourier τ, χ.fourier_mul_inverseFourier hτ,
    χ.inverseFourier_mul_fourier hτ⟩, rfl⟩

end TYBicharacter

/-- On a finite abelian group, the invertible solutions of the normalized
Table 1 equations are precisely the Fourier data. For a general input group,
`RecouplingRows.mul_comm_of_invertible` first gives commutativity. -/
theorem normalizedSolutions_iff {A k : Type*} [CommGroup A] [Field k]
    [Fintype A] [DecidableEq A] (χ d : A → A → kˣ) (T : Matrix A A k) :
    (NormalPentagonRows χ d T ∧ IsUnit T) ↔
      ∃ (B : TYBicharacter A k) (τ : k),
        (Fintype.card A : k) * τ ^ 2 = 1 ∧
        χ = (fun a b => B.pairing a b) ∧ d = χ ∧ T = B.fourier τ := by
  constructor
  · rintro ⟨h, hT⟩
    let r := h.toRecouplingRows
    let B : TYBicharacter A k :=
      { pairing := r.pairing
        symmetric := r.symmetric hT
        nondegenerate := by
          intro a ha
          by_contra! htrivial
          apply ha
          apply r.separates hT
          intro b
          rw [r.one_left]
          exact htrivial b }
    have hd : d = χ := funext fun a => funext fun b => (r.mixedScalar hT a b).2
    have hF : T = B.fourier (T 1 1) := by
      ext y x
      rw [B.fourier_apply]
      exact r.entry y x
    refine ⟨B, T 1 1, ?_, rfl, hd, hF⟩
    apply (B.normalPentagonRows_iff _).mp
    change NormalPentagonRows χ χ (B.fourier (T 1 1))
    rw [← hF]
    simpa only [hd] using h
  · rintro ⟨B, τ, hτ, rfl, rfl, rfl⟩
    exact ⟨(B.normalPentagonRows_iff τ).mpr hτ, B.fourier_isUnit hτ⟩

end TYSemigroups
