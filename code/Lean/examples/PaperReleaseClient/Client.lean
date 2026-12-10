import Client.Classification
import TYSemigroups.Examples.IdempotentGradedRecognition
import TYSemigroups.Examples.ComplexCyclicFourier
import TYSemigroups.Examples.ComplexCommutatorClosures
import TYSemigroups.Examples.ComplexThreeRedDrawing
import TYSemigroups.Examples.IsingBraidMatrices
import TYSemigroups.Examples.IsingPhaseTable
import TYSemigroups.SecondIndicator

/-! Applications from a separate Lake package. The two commutators below
use the positive pivotal structure and concrete, opposite choices of TY sign. -/
open CategoryTheory TYSemigroups TYSemigroups.Examples TYSemigroups.Diagram
open TYSemigroups.Examples.ComplexCyclic

namespace PaperReleaseClient
noncomputable section

local instance : Fact ((Fintype.card C₃ : ℂ) * (τ₃ (-1))^2 = 1) := ⟨norm₃ _ (by norm_num)⟩
local instance : Fact ((Fintype.card C₄ : ℂ) * (τ₄ 1)^2 = 1) := ⟨norm₄ _ (by norm_num)⟩

/-- Closing the order-three word with negative τ still gives the positive-dimensional value. -/
theorem negative_cubic_closure :
    RedPowerTrace.ambientClosure (GroupIdeal.whole C₃) χ₃ (Pivotal.positiveSign (norm₃ (-1) (by norm_num)))
      3 (by decide) (cubicCommutator (τ₃ (-1))) =
        (3 * (Real.sqrt 3 : ℂ) * ζ) • 𝟙 _ :=
  cubicCommutator_closure

theorem positive_quartic_closure :
    RedPowerTrace.ambientClosure (GroupIdeal.whole C₄) χ₄ (Pivotal.positiveSign (norm₄ 1 (by norm_num)))
      3 (by decide) (quarticCommutator (τ₄ 1)) = (-8 * Complex.I) • 𝟙 _ :=
  quarticCommutator_closure

/-- Apply a specific entry of the actual associator and of its inverse. -/
theorem two_fourier_entries :
    forward χ₄ (norm₄ 1 (by norm_num)) g₄ g₄ = -Complex.I / 2 ∧
    backward χ₄ (norm₄ 1 (by norm_num)) g₄ g₄ = Complex.I / 2 := by
  constructor
  · have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 1) (C4_forward 1 (by norm_num))
    change _ = τ₄ 1 * (-Complex.I) at h
    rw [← show order₄ 1 = g₄ from rfl]
    calc
      _ = τ₄ 1 * (-Complex.I) := h
      _ = _ := by unfold τ₄; ring
  · have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 1) (C4_backward 1 (by norm_num))
    change _ = τ₄ 1 * Complex.I at h
    rw [← show order₄ 1 = g₄ from rfl]
    calc
      _ = τ₄ 1 * Complex.I := h
      _ = _ := by unfold τ₄; ring

open ThreeRedTrees in
/-- The opposite orientation to Example 6A.9, retained for r16 clients. -/
theorem corrected_source_column :
    let J := GroupIdeal.whole C₃
    let D := globalRelations J χ₃ (τ₃ (-1))
    compQ D (leftProjector J χ₃ g₃) (compQ D (rightProjector J χ₃ g₃) (leftProjector J χ₃ 1)) =
        (ζ⁻¹ / 3) • matrixUnit J χ₃ 1 g₃ :=
  drawnSandwich_complex (-1) (by norm_num)

open ThreeRedTrees in
/-- The first pictured morphism in each example, read from the lower channel upward. -/
theorem printed_sandwiches :
    let J := GroupIdeal.whole C₃
    let D := globalRelations J χ₃ (τ₃ (-1))
    let L := leftProjector J χ₃ (τ := τ₃ (-1))
    let R := rightProjector J χ₃ (τ := τ₃ (-1))
    let M := matrixUnit J χ₃ (τ := τ₃ (-1))
    compQ D (L 1) (compQ D (R g₃) (L g₃)) = (ζ / 3) • M g₃ 1 ∧
    compQ D (L 1) (compQ D (R 1) (L g₃)) = (1 / 3 : ℂ) • M g₃ 1 :=
  ⟨example6A9_as_printed (-1) (by norm_num), example6B7_as_printed (-1) (by norm_num)⟩

open IsingPhaseTable in
/-- In the fourth row, follow the sign of β through to the positive-pivot red twist. -/
theorem fourth_row_other_root :
    (twist .minus .plus (Pivotal.minusSign ℂ)).val.hom.app
       (Braiding.balanceStrand J ComplexOrderTwo.bicharacter (τ := tau .minus) none) =
      (-phase 3) • 𝟙 _ := by
  simpa [twistExponent, Pivotal.minusSign] using red_twist_table .minus .plus (Pivotal.minusSign ℂ)

open ErasedWord in
/-- In the negative normalization the canonical second indicator is −1. -/
theorem negative_cubic_indicator :
    let J := GroupIdeal.whole C₃
    letI := additiveMonoidalCategory J χ₃ (norm₃ (-1) (by norm_num))
    letI := groupIdealAdditiveRigid χ₃ (norm₃ (-1) (by norm_num))
    letI := additiveMonoidalPreadditive J χ₃ (norm₃ (-1) (by norm_num))
    letI := additiveMonoidalLinear J χ₃ (norm₃ (-1) (by norm_num))
    LinearMap.trace ℂ _ (Pivotal.secondIndicatorOperator
      ((positivePivotal χ₃ (τ := τ₃ (-1))).val.app (simpleSum J χ₃ (τ := τ₃ (-1)) none))) = -1 := by
  dsimp only
  rw [secondIndicator_positive_red, card₃, Nat.cast_ofNat, τ₃, div_mul_cancel₀]
  intro h
  have := sqrt₃_sq
  rw [h] at this
  norm_num at this

open IdempotentGrading in
/-- Distinct H³ classes cannot become equivalent by simultaneously relabelling
the three simple objects, even with no specified action on them. -/
theorem inequivalent_three_label_twists
    (ω η : BlackCocycle.Cocycle M₃ ℂˣ)
    (hω : BlackCocycle.Normalized ω.val) (hη : BlackCocycle.Normalized η.val)
    (different : BlackCocycle.classOf M₃ ℂˣ ω ≠ BlackCocycle.classOf M₃ ℂˣ η) :
    ¬∃ E : BlackGraded.Space M₃ ℂ ≌ BlackGraded.Space M₃ ℂ,
      E.functor.Additive ∧ E.functor.Linear ℂ ∧
      Nonempty (@Functor.CoreMonoidal _ _ (BlackGraded.monoidal ω.val ω.property hω)
        _ _ (BlackGraded.monoidal η.val η.property hη) E.functor) :=
  fun h => different ((gradedEquivalence_iff_class_eq ω η hω hη).mp h)

end
end PaperReleaseClient
