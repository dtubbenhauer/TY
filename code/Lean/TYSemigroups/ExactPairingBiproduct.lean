import TYSemigroups.BlackGaugeSumDuals
import TYSemigroups.BlackMonoidalRecognition
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Finite biproducts of exact pairs in a monoidal preadditive category -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

private def actualUnitData : (Semigroupal.ofMonoidal C).UnitData where
  obj := 𝟙_ C
  left := leftUnitor
  right := rightUnitor
  left_natural f := by simp [Semigroupal.ofMonoidal]
  right_natural f := by simp [Semigroupal.ofMonoidal]
  triangle X Y := by simp [Semigroupal.ofMonoidal]

private theorem actualBiadditive : (Semigroupal.ofMonoidal C).Biadditive where
  zero_left f := by simp [Semigroupal.ofMonoidal]
  zero_right f := by simp [Semigroupal.ofMonoidal]
  add_left f g h := by simp [Semigroupal.ofMonoidal,MonoidalPreadditive.add_tensor]
  add_right f g h := by simp [Semigroupal.ofMonoidal,MonoidalPreadditive.tensor_add]

/-- The diagonal cup and cap for a finite biproduct of arbitrary exact pairs.
No rigidity assumption on the ambient category is needed. -/
def exactPairingBiproduct [HasFiniteBiproducts C] {J : Type} [Fintype J]
    (X Y : J → C) (pair : ∀ j, ExactPairing (X j) (Y j)) : ExactPairing (⨁ X) (⨁ Y) := by
  let P := Semigroupal.ofMonoidal C
  let U := actualUnitData (C:=C)
  let B := actualBiadditive (C:=C)
  let M := Mat_.mk J X
  let N := Mat_.mk J Y
  have e (j : J) : letI := U.monoidal; ExactPairing (X j) (Y j) := by
    let q := pair j
    refine @ExactPairing.mk C _ U.monoidal (X j) (Y j) q.coevaluation' q.evaluation' ?_ ?_
    · simpa only [U,actualUnitData,Semigroupal.UnitData.monoidal,Semigroupal.ofMonoidal,
        MonoidalCategory.ofTensorHom,id_tensorHom,tensorHom_id] using q.coevaluation_evaluation'
    · simpa only [U,actualUnitData,Semigroupal.UnitData.monoidal,Semigroupal.ofMonoidal,
        MonoidalCategory.ofTensorHom,id_tensorHom,tensorHom_id] using q.evaluation_coevaluation'
  letI := (U.onSums B).monoidal
  let E : (Semigroupal.ofMonoidal C).Equivalence (Semigroupal.ofMonoidal (Mat_ C)) :=
    Semigroupal.embeddingEquivalence P B
  letI : E.underlying.functor.Monoidal := E.coreMonoidal.toMonoidal
  letI : ExactPairing M N := Semigroupal.UnitData.sumExactPairing P B U X Y e
  letI : ExactPairing (E.underlying.functor.obj (⨁ X)) (E.underlying.functor.obj (⨁ Y)) :=
    exactPairingCongr (Semigroupal.singletonBiproduct M).symm (Semigroupal.singletonBiproduct N).symm
  exact exactPairingOfFullyFaithful E.underlying.functor _ _
end
end TYSemigroups
