import TYSemigroups.ReversedWordDuals
import TYSemigroups.FiniteSumDuals

/-! Rigidity of the additive local diagram category. Each chosen dual is a
finite sum of reversed words, with identity summand index and the usual
inverse strands. -/

open CategoryTheory MonoidalCategory

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ

/-- Reverse and invert the boundary of every summand of a diagram object. -/
noncomputable def dualSum (M : Mat_ (Object D)) : Mat_ (Object D) where
  ι := M.ι
  X i := ⟨reversedWord (inverseStrand I) (M.X i).word⟩

/-- The two exact pairings of a finite sum when every label lies in the
group ideal. The cup and cap use matching summand indices. -/
noncomputable def fullIdealSumPairings (h : Function.Surjective I.incl)
    (M : Mat_ (Object D)) :
    letI := additiveMonoidalCategory I χ hτ
    ExactPairing M (dualSum I χ M) × ExactPairing (dualSum I χ M) M := by
  letI := monoidal I χ hτ
  letI := additiveMonoidalCategory I χ hτ
  let Y := (dualSum I χ M).X
  exact ⟨finiteSumExactPairing I χ hτ M.X Y
      (fun i => (fullIdealWordPairings I χ hτ h (M.X i).word).1),
    finiteSumExactPairing I χ hτ Y M.X
      (fun i => (fullIdealWordPairings I χ hτ h (M.X i).word).2)⟩

/-- The full-ideal case of the ambient rigidity criterion. Both duals use
the specified reversed diagram words and actual fusion and splitting maps. -/
noncomputable def fullIdealAdditiveRigid (h : Function.Surjective I.incl) :
    letI := additiveMonoidalCategory I χ hτ
    RigidCategory (Mat_ (Object D)) := by
  letI := additiveMonoidalCategory I χ hτ
  exact {
    rightDual M := {rightDual := dualSum I χ M, exact := (fullIdealSumPairings I χ hτ h M).1}
    leftDual M := {leftDual := dualSum I χ M, exact := (fullIdealSumPairings I χ hτ h M).2} }

/-- The local group-ideal presentation, with unit the identity of A,
is rigid over the original coefficient field. -/
noncomputable def groupIdealAdditiveRigid :
    letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
    RigidCategory (Mat_ (Object (globalRelations (GroupIdeal.whole A) χ τ))) :=
  fullIdealAdditiveRigid (GroupIdeal.whole A) χ hτ (GroupIdeal.whole_surjective A)

end TYSemigroups.Diagram.ErasedWord
