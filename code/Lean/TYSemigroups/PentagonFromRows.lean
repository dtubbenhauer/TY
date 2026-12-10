import TYSemigroups.PentagonRows

/-!
# The component pentagon from the normalized scalar rows

The equation is zero on both sides as soon as one of the six fixed
boundary vertices is inadmissible. For admissible boundaries, the choices
of the four inputs give the sixteen patterns in Table 1 of §4C.
-/

namespace TYSemigroups.VertexGauge.RawCoefficients

variable {G k : Type*} [Group G] [Field k] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
private theorem admissible_of_entry_ne_zero (R : RawCoefficients G k)
    {r s t o e f : Option G} (h : R.entry r s t o e f ≠ 0) :
    admissible r s e ∧ admissible e t o ∧ admissible s t f ∧ admissible r f o := by
  classical
  by_contra bad
  simp [entry, bad] at h

private def component (R : RawCoefficients G k) (r s t w e f k' l o : Option G) : Prop :=
  sumMiddle s t (fun h => R.entry s t w l h k' * R.entry r h w o f l *
    R.entry r s t f e h) = R.entry r s k' o e l * R.entry e t w o f k'

private def boundary (r s t w e f k' l o : Option G) : Prop :=
  admissible r s e ∧ admissible e t f ∧ admissible f w o ∧
  admissible t w k' ∧ admissible s k' l ∧ admissible r l o

omit [DecidableEq G] in
private theorem component_of_bad_boundary (R : RawCoefficients G k)
    {r s t w e f k' l o : Option G} (bad : ¬ boundary r s t w e f k' l o) :
    component R r s t w e f k' l o := by
  classical
  have lhs (h : Option G) : R.entry s t w l h k' * R.entry r h w o f l *
      R.entry r s t f e h = 0 := by
    by_contra p
    obtain ⟨p₁₂, p₃⟩ := mul_ne_zero_iff.mp p
    obtain ⟨p₁, p₂⟩ := mul_ne_zero_iff.mp p₁₂
    obtain ⟨_, _, h₄, h₅⟩ := admissible_of_entry_ne_zero R p₁
    obtain ⟨_, h₃, _, h₆⟩ := admissible_of_entry_ne_zero R p₂
    obtain ⟨h₁, h₂, _, _⟩ := admissible_of_entry_ne_zero R p₃
    exact bad ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  have rhs : R.entry r s k' o e l * R.entry e t w o f k' = 0 := by
    by_contra p
    obtain ⟨q₁, q₂⟩ := mul_ne_zero_iff.mp p
    obtain ⟨h₁, _, h₅, h₆⟩ := admissible_of_entry_ne_zero R q₁
    obtain ⟨h₂, h₃, h₄, _⟩ := admissible_of_entry_ne_zero R q₂
    exact bad ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  unfold component
  simp only [lhs, rhs]
  cases s <;> cases t <;> simp [sumMiddle]

private theorem good {χ d : G → G → kˣ} {T : Matrix G G k}
    (rows : NormalPentagonRows χ d T) (r s t w e f k' l o : Option G)
    (hb : boundary r s t w e f k' l o) :
    component (normalized χ d T) r s t w e f k' l o := by
  classical
  rcases hb with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

  -- Resolve the five boundary labels in the order determined by the two outer trees.
  cases r <;> cases s <;> cases t <;> cases w <;>
    simp only [admissible] at h₁ <;>
    (first | subst e | (obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₁)) <;>
    simp only [admissible] at h₂ <;>
    (first | subst f | (obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₂)) <;>
    simp only [admissible] at h₃ <;>
    (first | subst o | (obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₃)) <;>
    simp only [admissible] at h₄ <;>
    (first | subst k' | (obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₄)) <;>
    simp only [admissible] at h₅ <;>
    (first | subst l | (obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₅)) <;>
    simp [admissible, mul_assoc] at h₆ <;>
    simp [component, sumMiddle, entry, admissible, scalar, normalized, mul_assoc] at *


  -- mmmm
  · rename_i a x c
    simpa +contextual [mul_assoc] using rows.mmmm a c x
  -- mmma
  · rename_i a x y
    simpa +contextual [← eq_mul_inv_iff_mul_eq, mul_comm] using rows.mmma a x y
  -- mmam
  · rename_i a x y
    simpa only [mul_comm] using rows.mmam a x y
  -- mamm
  · rename_i a x y
    simpa only [mul_comm] using rows.mamm a x y
  -- mamb
  · rename_i a b x
    simpa [mul_comm] using (congrArg Units.val (rows.mamb a b (x*b))).symm
  -- mabm
  · rename_i a b x
    exact congrArg Units.val (rows.mabm a b x)
  -- ammm
  · rename_i a x y
    simpa +contextual [← eq_inv_mul_iff_mul_eq] using rows.ammm a x y
  -- ammb (the middle sum has one admissible label)
  · rename_i a c x y
    have hy : (a⁻¹ * x) * c = y := by rw [mul_assoc, ← h₆, inv_mul_cancel_left]
    rw [Finset.sum_eq_single (a⁻¹*x)]
    · simp [h₆, hy]
    · intro b _ hb
      have hne : a * b ≠ x := fun he => hb (eq_inv_mul_iff_mul_eq.mpr he)
      simp [hne]
    · simp
  -- ambm
  · rename_i a b x y
    subst x
    simpa [mul_comm] using (congrArg Units.val (rows.ambm a b (a*y))).symm
  -- ambc
  · rename_i a b c
    simpa [mul_comm] using (congrArg Units.val (rows.ambc a b c)).symm
  -- abmm
  · simp [h₆]
  -- abmc
  · rename_i a b c
    simpa [mul_comm] using (congrArg Units.val (rows.abmc a b c)).symm


/-- Sufficiency in Lemma 4C.1 for every component, with zero at all
inadmissible indices. The indexing group need not be abelian. -/
theorem componentPentagon_of_normalRows {χ d : G → G → kˣ} {T : Matrix G G k}
    (rows : NormalPentagonRows χ d T) : (normalized χ d T).ComponentPentagon := by
  classical
  intro r s t w e f k' l o
  by_cases hb : boundary r s t w e f k' l o
  · exact good rows r s t w e f k' l o hb
  · exact component_of_bad_boundary _ hb

/-- Lemma 4C.1 at the level of the normalized coordinate equation (4B.2). -/
theorem componentPentagon_iff_normalRows {χ d : G → G → kˣ} {T : Matrix G G k} :
    (normalized χ d T).ComponentPentagon ↔ NormalPentagonRows χ d T :=
  ⟨normalRows_of_componentPentagon, componentPentagon_of_normalRows⟩

/-- For TY Fourier coefficients, the local component pentagon is equivalent
to the single normalization on τ in any characteristic. -/
theorem fourier_componentPentagon_iff {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]
    (χ : TYBicharacter A k) (τ : k) :
    (normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ)).ComponentPentagon ↔
      (Fintype.card A : k) * τ ^ 2 = 1 :=
  componentPentagon_iff_normalRows.trans (χ.normalPentagonRows_iff τ)

end TYSemigroups.VertexGauge.RawCoefficients
