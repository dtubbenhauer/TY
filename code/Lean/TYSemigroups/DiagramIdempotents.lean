import TYSemigroups.ErasedEvaluation
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Splitting idempotents in the additive diagram category (Remark 5D.5)

Take a basis of the image of each idempotent channel matrix. Inclusion of
that image and projection onto it give a splitting in the same category
of finite coordinate families. Transport along evaluation realizes the
splitting on finite sums of actual diagram words.
-/

namespace TYSemigroups.Diagram

open CategoryTheory

universe u

instance channelIdempotents (L k : Type*) [Field k] :
    IsIdempotentComplete (ChannelFamily.{u} L k) where
  idempotents_split X f hf := by
    classical
    let V (r : L) := LinearMap.range (f r)
    let J (r : L) := ULift.{u} (Fin (Module.finrank k (V r)))
    let Y : ChannelFamily.{u} L k := ⟨J⟩
    let coords (r : L) : V r ≃ₗ[k] (J r → k) :=
      ((Module.finBasis k (V r)).reindex Equiv.ulift.symm).equivFun
    let incl : Y ⟶ X := fun r => (V r).subtype.comp (coords r).symm.toLinearMap
    let proj : X ⟶ Y := fun r => (coords r).toLinearMap.comp (f r).rangeRestrict
    refine ⟨Y, incl, proj, ?_, ?_⟩
    · funext r
      apply LinearMap.ext
      intro x
      change coords r ((f r).rangeRestrict ((coords r).symm x : X.index r → k)) = x
      rw [← (coords r).apply_symm_apply x]
      congr 1
      have fixed (v : V r) : (f r).rangeRestrict v.1 = v := by
        rcases v with ⟨_, ⟨y, rfl⟩⟩
        exact Subtype.ext (LinearMap.congr_fun (congrFun hf r) y)
      simpa only [LinearEquiv.symm_apply_apply] using fixed ((coords r).symm x)
    · funext r
      apply LinearMap.ext
      intro x
      change (((coords r).symm ((coords r) ((f r).rangeRestrict x)) : V r) : X.index r → k) = _
      rw [(coords r).symm_apply_apply]
      rfl

/-- Every idempotent on a finite sum of presented nonempty words splits. -/
theorem positiveDiagram_idempotentComplete {A S k : Type*} [CommGroup A] [Semigroup S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1) :
    IsIdempotentComplete (Mat_ (Object (globalRelations I χ τ))) :=
  (Idempotents.isIdempotentComplete_iff_of_equivalence (additiveEvaluationEquivalence I χ τ H)).mpr
    inferInstance

/-- The splitting statement includes the actual empty boundary for a monoid. -/
theorem reducedDiagram_idempotentComplete {A S k : Type*} [CommGroup A] [Monoid S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ ^ 2 = 1) :
    IsIdempotentComplete (Mat_ (ErasedWord.Object (globalRelations I χ τ))) :=
  (Idempotents.isIdempotentComplete_iff_of_equivalence (ErasedWord.evaluationEquivalence I χ τ H)).mpr
    inferInstance

end TYSemigroups.Diagram
