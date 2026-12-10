import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! Tensor products of exact pairings. Nest the two cups and the two caps,
so the dual factors occur in reverse order. The middle cup and cap have
disjoint supports, and after interchanging them the two snakes cancel. -/

open CategoryTheory MonoidalCategory ExactPairing

namespace TYSemigroups

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Tensor two chosen dual pairs, reversing the dual boundary. -/
def tensorExactPairing (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    ExactPairing (X ⊗ Y) (Y' ⊗ X') where
  coevaluation' := η_ X X' ⊗≫ (X ◁ η_ Y Y') ▷ X' ⊗≫ 𝟙 _
  evaluation' := 𝟙 _ ⊗≫ (Y' ◁ ε_ X X') ▷ Y ⊗≫ ε_ Y Y'
  coevaluation_evaluation' := by
    calc
      _ = 𝟙 _ ⊗≫ Y' ◁ (X' ◁ η_ X X') ⊗≫
          Y' ◁ (((X' ⊗ X) ◁ η_ Y Y' ≫ ε_ X X' ▷ (Y ⊗ Y')) ▷ X') ⊗≫
          (ε_ Y Y' ▷ Y') ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫
          (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ▷ X' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [coevaluation_evaluation'', coevaluation_evaluation'']; monoidal
  evaluation_coevaluation' := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X) ▷ Y ⊗≫
          (X ◁ (η_ Y Y' ▷ (X' ⊗ X) ≫ (Y ⊗ Y') ◁ ε_ X X')) ▷ Y ⊗≫
          X ◁ (Y ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ Y ⊗≫
          X ◁ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'', evaluation_coevaluation'']; monoidal

end TYSemigroups
