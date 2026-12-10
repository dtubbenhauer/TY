import TYSemigroups.IdealRetractionComparison
import TYSemigroups.SemigroupalInverse

/-! # The diagram retraction on the reduced monoidal categories

Conjugate the positive diagram retraction by the equivalences with positive
representatives. The empty ambient word has representative `1_S`, and its
retracted representative is the strand `e` of the local empty word. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.IdealRelabelling
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Monoid S] [Fintype A]
    [Fintype S] [Field k] (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1) (I : GroupIdeal A S)
local notation "J" => GroupIdeal.whole A
local notation "Dₗ" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "Cₗ" => Mat_ (ErasedWord.Object Dₗ)
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "Rf" => functor (retractIdeal I) χ τ H
local notation "P" => ErasedWord.sumToPositive (I := I) (χ := χ) (τ := τ)
local notation "Q" => ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)

private noncomputable def repEquiv :
    letI := ErasedWord.additiveMonoidalCategory I χ H
    (Semigroupal.ofMonoidal C).Equivalence (additiveSemigroupal D) := by
  letI := ErasedWord.additiveMonoidalCategory I χ H
  exact {
    underlying := (P).asEquivalence
    comparison := {
      μ := ErasedWord.sumAppendContract I χ τ
      natural := ErasedWord.sumAppendContract_natural I χ τ
      assoc := fun U V W => by
        change sumTensorMap D _ _ ≫ _ ≫ (P).map (α_ U V W).hom = _
        rw [ErasedWord.monoidal_associator_eq I χ H]
        exact ErasedWord.sumAppendContract_assoc I χ H U V W } }

/-- Retraction on all finite sums of reduced diagram words. -/
noncomputable def reducedRetraction : C ⥤ Cₗ :=
  (P ⋙ (Rf).mapMat_) ⋙ (Q).asEquivalence.inverse

instance reducedRetraction_faithful : (reducedRetraction χ H I).Faithful := by
  unfold reducedRetraction
  infer_instance

/-- Tensorator and associativity coherence of the reduced retraction. -/
noncomputable def reducedRetractionComparison :
    letI := ErasedWord.additiveMonoidalCategory I χ H
    letI := ErasedWord.additiveMonoidalCategory J χ H
    (Semigroupal.ofMonoidal C).Comparison (Semigroupal.ofMonoidal Cₗ) (reducedRetraction χ H I) := by
  letI := ErasedWord.additiveMonoidalCategory I χ H
  letI := ErasedWord.additiveMonoidalCategory J χ H
  exact ((repEquiv χ H I).comparison.comp ((retractIdeal I).sumsSemigroupal χ H)).comp
    (repEquiv χ H J).inverseComparison

/-- The two literal empty-word objects correspond under the retraction. -/
noncomputable def reducedRetractionUnit :
    letI := ErasedWord.additiveMonoidalCategory I χ H
    letI := ErasedWord.additiveMonoidalCategory J χ H
    𝟙_ Cₗ ≅ (reducedRetraction χ H I).obj (𝟙_ C) := by
  letI := ErasedWord.additiveMonoidalCategory I χ H
  letI := ErasedWord.additiveMonoidalCategory J χ H
  let e : (Q).obj (𝟙_ Cₗ) ≅ (Rf).mapMat_.obj ((P).obj (𝟙_ C)) :=
    permuteIso (Equiv.refl _) (fun _ => eqToIso (congrArg (Object.mk (R:=Dₗ))
      (show (Word.one (some (1 : A))) = (retractIdeal I).word (.one (some 1)) by
        simp [word, lbl, retractIdeal, Word.one, I.retraction_one])))
  exact (Q).asEquivalence.unitIso.app (𝟙_ Cₗ) ≪≫ (Q).asEquivalence.inverse.mapIso e

end TYSemigroups.Diagram.IdealRelabelling
