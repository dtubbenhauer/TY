import TYSemigroups.ThreeRedDiagrams

/-! # The red cup and cap over the local unit (Lemma 7B.2)

These are equalities in the diagram quotient with a black boundary labelled
by the identity of the ideal. No unit in the ambient semigroup is needed.
-/
namespace TYSemigroups.Diagram.RedDuality

open ThreeRedTrees
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ

private def unitChannel (s : S) (hs : I.incl 1 = s) : outputs I none none :=
  ⟨some s, by classical subst s; simp [outputs, FusionRules.simple]⟩

/-- The splitting vertex at the local unit. The equality permits using a
different expression for its black label, e.g. a coincident global unit. -/
noncomputable def cup (s : S) (hs : I.incl 1 = s) :
    Hom D (.one (some s)) pair := ofRaw D (.incl none none (unitChannel I s hs))

/-- The normalized cap at the same channel. -/
noncomputable def cap (s : S) (hs : I.incl 1 = s) :
    Hom D pair (.one (some s)) := τ⁻¹ • ofRaw D (.proj none none (unitChannel I s hs))

/-- Closing the specified red cup with its cap gives the loop parameter. -/
theorem loop (s : S) (hs : I.incl 1 = s) :
    compQ D (cup I χ s hs) (cap I χ s hs) = τ⁻¹ • ofRaw D (.id (.one (some s))) := by
  rw [cup, cap, map_smul]
  exact congrArg (τ⁻¹ • ·) (vertex_cancel D none none (unitChannel I s hs))

private abbrev rb (s : S) : outputs I none (some s) :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

private abbrev br (s : S) : outputs I (some s) none :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
include hτ

omit [CommGroup A] in
private theorem tau_ne : τ ≠ 0 := by
  intro h
  simp [h] at hτ

/-- The right splitting tree followed by the left fusion tree. The first
and last vertices insert and remove the local black unit at the boundary. -/
theorem right_left_snake (s : S) (hs : I.incl 1 = s) :
    compQ D
      (compQ D (ofRaw D (.incl _ _ (rb (I := I) s)))
        (tensorQ D (ofRaw D (.id red)) (cup I χ s hs)))
      (compQ D (tensorQ D (cap I χ s hs) (ofRaw D (.id red)))
        (ofRaw D (.proj _ _ (br (I := I) s)))) = ofRaw D (.id red) := by
  classical
  subst s
  have H := overlap_right_left I χ (τ := τ) (1 : A) 1
  simp only [TYBicharacter.inverseFourier, TYBicharacter.value_one_left, mul_one] at H
  simp only [cap, map_smul, LinearMap.smul_apply, tensorQ_ofRaw, compQ_ofRaw]
  change τ⁻¹ • compQ D (IR D 1) (PL D 1) = _
  rw [H, smul_smul, inv_mul_cancel₀ (tau_ne hτ), one_smul]

/-- The opposite orientation uses the forward Fourier overlap. -/
theorem left_right_snake (s : S) (hs : I.incl 1 = s) :
    compQ D
      (compQ D (ofRaw D (.incl _ _ (br (I := I) s)))
        (tensorQ D (cup I χ s hs) (ofRaw D (.id red))))
      (compQ D (tensorQ D (ofRaw D (.id red)) (cap I χ s hs))
        (ofRaw D (.proj _ _ (rb (I := I) s)))) = ofRaw D (.id red) := by
  classical
  subst s
  have H := overlap_left_right I χ hτ (1 : A) 1
  simp only [TYBicharacter.fourier_apply, TYBicharacter.value_one_left, inv_one, mul_one] at H
  simp only [cap, map_smul, LinearMap.smul_apply, tensorQ_ofRaw, compQ_ofRaw]
  change τ⁻¹ • compQ D (IL D 1) (PR D 1) = _
  rw [H, smul_smul, inv_mul_cancel₀ (tau_ne hτ), one_smul]

end TYSemigroups.Diagram.RedDuality
