import TYSemigroups.BraidClosureIsing

/-! # The unit-to-unit hexagon entry of Example 8B.9

Both routes are evaluated with the weights extracted from the complex group-ideal
diagram braiding. The left route uses both possible intermediate channels.
-/

namespace TYSemigroups.Examples.IsingClosure
open ComplexOrderTwo BraidingOutsideIdeal Diagram Diagram.Braiding Complex
open scoped Classical
noncomputable section

local notation "J" => GroupIdeal.whole C₂
local notation "tauI" => sqrtTwo⁻¹
local notation "H₀" => normalization sqrtTwo_sq
local notation "d" => diagramCoefficients J bicharacter H₀ crossing
local notation "w" => Coefficients.weights J d
local notation "l₀" => redLeftChannel J 1
local notation "r₀" => redRightChannel J 1

private theorem actualWeights : d = normalCoefficients J bicharacter parameters := by
  rw [diagram_coefficients J bicharacter H₀ crossing mul_comm (by decide)]
  exact congrArg (normalCoefficients J bicharacter) recovered

private theorem localEntry (a b : C₂) :
    Fentry J bicharacter (τ := tauI) none none none none (some a) (some b) =
      bicharacter.fourier tauI b a := by
  exact (simpleAssociator_entry J bicharacter H₀ _ _ _ _ (redLeftChannel J a)
    (redRightChannel J b)).symm.trans (simpleAssociator_fourier J bicharacter H₀ a b)

/-- Contribution of a specified internal channel to the first route. -/
def hexagonIntermediate (a : C₂) : ℂ :=
  Fentry J bicharacter (τ := tauI) none none none none (some 1) (some a) *
    (w none (some a) none (by simp [outputs, FusionRules.simple]) : ℂ) *
    Fentry J bicharacter (τ := tauI) none none none none (some a) (some 1)

theorem hexagonIntermediate_values :
    hexagonIntermediate 1 = 1 / 2 ∧ hexagonIntermediate g = -I / 2 := by
  have hq : (parameters.q g : ℂ) = -I := by
    simp [parameters, q, g_ne_one]
    rfl
  have norm : tauI ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, sqrtTwo_sq]
  have formula (a : C₂) : hexagonIntermediate a = tauI^2 * (parameters.q a : ℂ) := by
    have hr : bicharacter.value a 1 = 1 := (bicharacter.value_symm a 1).trans (bicharacter.value_one_left _)
    simp only [hexagonIntermediate, localEntry, actualWeights, Coefficients.weights,
      Coefficients.value, normalCoefficients, bicharacter.fourier_apply,
      bicharacter.value_one_left, hr, inv_one, mul_one,
      show (J).retraction a = a from (J).retraction_incl a]
    change tauI * (parameters.q a : ℂ) * tauI = _
    ring
  rw [formula, formula, norm, parameters.toRefinement.q_one, hq]
  constructor <;> push_cast <;> ring

private theorem intermediate_channels :
    (Finset.univ : Finset (RightChannel J none none none none)) =
      {redRightChannel J 1, redRightChannel J g} := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨⟨v,hv⟩,hp⟩ := v
  obtain ⟨a,rfl⟩ : ∃ a, some ((J).incl a) = v := by simpa [outputs,FusionRules.simple] using hv
  rcases cases_eq a with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Resolve the first route through both intermediates. The rows and columns
are channels of the actual diagram braiding in the fixed tree coordinates. -/
theorem hexagon_recouple_entry :
    hexLeft J bicharacter (τ := tauI) w l₀ r₀ = (1 - I) / 2 := by
  have hne : redRightChannel J 1 ≠ redRightChannel J g := by
    intro h
    exact g_ne_one (Option.some.inj (congrArg (fun p : RightChannel J none none none none => p.1.1) h)).symm
  rw [hexLeft, intermediate_channels, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  change hexagonIntermediate 1 + hexagonIntermediate g = _
  rw [hexagonIntermediate_values.1, hexagonIntermediate_values.2]
  ring

/-- The second route is two positive unit-channel crossings separated by F. -/
theorem hexagon_cross_entry :
    hexRight J bicharacter (τ := tauI) w l₀ r₀ = (beta : ℂ) * tauI * (beta : ℂ) := by
  rw [actualWeights]
  change _ * Fentry J bicharacter (τ := tauI) none none none none (some 1) (some 1) * _ = _
  simp [localEntry, bicharacter.fourier_apply, Coefficients.weights, Coefficients.value,
    normalCoefficients, redLeftChannel, redRightChannel, parameters.toRefinement.q_one,
    (J).retraction_incl, parameters, q]

/-- Both categorical hexagon routes give the same explicitly evaluated entry. -/
theorem hexagon_unit_to_unit :
    hexLeft J bicharacter (τ := tauI) w l₀ r₀ = (1-I)/2 ∧
    hexRight J bicharacter (τ := tauI) w l₀ r₀ = (1-I)/2 := by
  have rows := (coordinate_rows J bicharacter H₀
    ((treeBasisSemigroupalEquivalence J bicharacter H₀).braidingEquiv.symm crossing)).1
  have route := (((d).vertexHexagon_iff J bicharacter mul_comm).mpr rows) _ _ _ _ l₀ r₀
  exact ⟨hexagon_recouple_entry, route.symm.trans hexagon_recouple_entry⟩

end
end TYSemigroups.Examples.IsingClosure
