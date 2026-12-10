import TYSemigroups.VertexCapSlides
import TYSemigroups.Examples.IsingPhaseTable

/-! # The canonical bends of the order-two channel vertex, Example 7E.5 -/
namespace TYSemigroups.Examples.IsingPhaseTable
open ComplexOrderTwo Diagram Diagram.DualChannels Diagram.VertexSlides
noncomputable section

private theorem admissible (a : C₂) : out none none (some a) := by
  simp [out, outputs, FusionRules.simple, GroupIdeal.whole]

/-- For the canonical pivot, the left and right bends of the same red-red
projection have coefficients `(1/√2, 1/√2)` at positive normalization
and `(1/√2, -1/√2)` at negative normalization. -/
theorem channel_cup_slides (ν : Polarity) (a : C₂) :
    let ρ := Pivotal.positiveSign (normalized ν)
    let r := match ν with
      | .plus => sqrtTwo⁻¹
      | .minus => -sqrtTwo⁻¹
    leftBend bicharacter (normalized ν) ρ (projection bicharacter (τ:=tau ν) (admissible a)) =
      sqrtTwo⁻¹ • splitting bicharacter (τ:=tau ν) (bend_channel (admissible a)) ∧
    rightBend bicharacter (normalized ν) (projection bicharacter (τ:=tau ν) (admissible a)) =
      r • splitting bicharacter (τ:=tau ν) (bendRight_channel (admissible a)) := by
  dsimp only
  rw [leftBend_projection, rightBend_projection, ← canonical_sign ν]
  cases ν <;> simp [leftCoefficient, bendCoefficient, PivotalCharacters.colour, tau, sign,
    Pivotal.plusSign, Pivotal.minusSign]

/-- The inverse slides are the two cap diagrams on the bent splitting
vertices. Their coefficients are the reciprocals of the cup-slide pair. -/
theorem channel_cap_slides (ν : Polarity) (a : C₂) :
    let ρ := Pivotal.positiveSign (normalized ν)
    let r := match ν with
      | .plus => sqrtTwo
      | .minus => -sqrtTwo
    (leftBend bicharacter (normalized ν) ρ (x:=none) (y:=none) (t:=some a)).symm
      (splitting bicharacter (τ:=tau ν) (bend_channel (admissible a))) =
        sqrtTwo • projection bicharacter (τ:=tau ν) (admissible a) ∧
    (rightBend bicharacter (normalized ν) (x:=none) (y:=none) (t:=some a)).symm
      (splitting bicharacter (τ:=tau ν) (bendRight_channel (admissible a))) =
        r • projection bicharacter (τ:=tau ν) (admissible a) := by
  dsimp only
  rw [leftCap_splitting bicharacter (normalized ν) (Pivotal.positiveSign (normalized ν)) (admissible a),
    rightCap_splitting bicharacter (normalized ν) (admissible a), ← canonical_sign ν]
  cases ν <;> simp [leftCoefficient, bendCoefficient, PivotalCharacters.colour, tau, sign,
    Pivotal.plusSign, Pivotal.minusSign]

end
end TYSemigroups.Examples.IsingPhaseTable
