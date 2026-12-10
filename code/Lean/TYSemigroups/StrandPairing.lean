import TYSemigroups.ErasedMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! Dual pairs of singleton strands under global-unit erasure. -/

namespace TYSemigroups.Diagram.ErasedWord

open CategoryTheory CategoryTheory.MonoidalCategory

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- The reduced word representing a single simple label. Its boundary is empty
exactly for the global black unit. -/
noncomputable abbrev strandObject (x : Option S) : Object D := ⟨strand x⟩

/-- Insert representative strands at an erased binary boundary. The inverse
operation contracts all occurrences of the global unit. -/
noncomputable def pairingBoundary (x y : Option S) :
    pos D (rep (strand x ++ strand y)) ≅ pos D ((Word.one x).append (.one y)) :=
  (appendContract D (strand x) (strand y)).symm ≪≫ positiveTensorIso D
    (eqToIso (congrArg (pos D) (rep_strand x))) (eqToIso (congrArg (pos D) (rep_strand y)))

/-- Transport an actual positive-word dual pair to the two reduced strands.
The unit comparison inserts the positive representative of the empty word.
The two tensor comparisons are the endpoint contraction diagrams. -/
noncomputable def singleStrandPairing (x y : Option S)
    (P : letI := positiveMonoidal I χ hτ
         ExactPairing (pos D (.one x)) (pos D (.one y))) :
    letI := monoidal I χ hτ
    ExactPairing (strandObject I χ (τ := τ) x) (strandObject I χ (τ := τ) y) := by
  letI := positiveMonoidal I χ hτ
  letI := monoidal I χ hτ
  letI := (representativeCoreMonoidal I χ hτ).toMonoidal
  letI : ExactPairing (pos D (.one x)) (pos D (.one y)) := P
  let F := toPositive D
  letI : ExactPairing (F.obj (strandObject I χ (τ := τ) x)) (F.obj (strandObject I χ (τ := τ) y)) :=
    exactPairingCongr (eqToIso (congrArg (pos D) (rep_strand x)))
      (eqToIso (congrArg (pos D) (rep_strand y)))
  apply exactPairingOfFaithful F (X := strandObject I χ (τ := τ) x) (Y := strandObject I χ (τ := τ) y)
    (show Hom D (strand y ++ strand x) [] from (pairingBoundary I χ (τ := τ) y x).hom ≫ P.evaluation')
    (show Hom D [] (strand x ++ strand y) from (P.coevaluation' : pos D (.one (some 1)) ⟶ pos D ((Word.one x).append (.one y))) ≫ (pairingBoundary I χ (τ := τ) x y).inv)
  · let i := eqToIso (congrArg (pos D) (rep_strand x))
    let j := eqToIso (congrArg (pos D) (rep_strand y))
    change ((appendContract D _ _).inv ≫ (j.hom ⊗ i.hom)) ≫ P.evaluation' =
      (appendContract D _ _).inv ≫ ((_ ◁ i.hom) ≫ (j.hom ▷ _) ≫ P.evaluation') ≫ 𝟙 _
    simp [tensorHom_def', Category.assoc]
  · let i := eqToIso (congrArg (pos D) (rep_strand x))
    let j := eqToIso (congrArg (pos D) (rep_strand y))
    change P.coevaluation' ≫ (i.inv ⊗ j.inv) ≫ (appendContract D _ _).hom =
      𝟙 _ ≫ ((P.coevaluation' ≫ _ ◁ j.inv) ≫ i.inv ▷ _) ≫ (appendContract D _ _).hom
    simp [tensorHom_def', Category.assoc]

/-- Explicit positive representative of the reduced cup. -/
theorem singleStrandPairing_cup (x y : Option S)
    (P : letI := positiveMonoidal I χ hτ
         ExactPairing (pos D (.one x)) (pos D (.one y))) :
    letI := positiveMonoidal I χ hτ
    letI := monoidal I χ hτ
    (singleStrandPairing I χ hτ x y P).coevaluation' =
      (show Hom D [] (strand x ++ strand y) from
        (P.coevaluation' : pos D (.one (some 1)) ⟶ pos D ((Word.one x).append (.one y))) ≫
          (pairingBoundary I χ (τ := τ) x y).inv) := rfl

/-- Explicit positive representative of the reduced cap. -/
theorem singleStrandPairing_cap (x y : Option S)
    (P : letI := positiveMonoidal I χ hτ
         ExactPairing (pos D (.one x)) (pos D (.one y))) :
    letI := positiveMonoidal I χ hτ
    letI := monoidal I χ hτ
    (singleStrandPairing I χ hτ x y P).evaluation' =
      (show Hom D (strand y ++ strand x) [] from
        (pairingBoundary I χ (τ := τ) y x).hom ≫ P.evaluation') := rfl

end TYSemigroups.Diagram.ErasedWord
