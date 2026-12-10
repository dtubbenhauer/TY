import TYSemigroups.UnitErasure
import TYSemigroups.AdditiveEvaluation
import TYSemigroups.AdditiveAssociator

/-! Tree bases and the additive evaluation on the global-unit-erased
monoid words. The empty boundary is included in each quantifier. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- Fixed tree-pair basis for reduced boundaries, including the empty boundary. -/
noncomputable def treeBasis (U V : ErasedWord S) :
    Basis (FixedPairs I χ τ (rep U) (rep V)) k (Hom D U V) :=
  fixedTreeBasis I χ τ hτ (rep U) (rep V)

attribute [local instance] CombFamily.finiteIndex

include hτ in
/-- Formula (5D.4) also applies to diagrams with empty boundary. -/
theorem treeDimension (U V : ErasedWord S) :
    Module.finrank k (Hom D U V) =
      ∑ t, Fintype.card ((fixedComb D).Index (rep U) t) *
        Fintype.card ((fixedComb D).Index (rep V) t) :=
  fixedTreeDimension I χ τ hτ (rep U) (rep V)

variable {I χ τ}

instance toPositive_additive : (toPositive D).Additive where
  map_add := rfl

/-- Extend the choice of representatives entrywise to matrices of diagrams. -/
noncomputable abbrev sumToPositive := (toPositive D).mapMat_

instance : (sumToPositive (I := I) (χ := χ) (τ := τ)).Full where
  map_surjective g := ⟨g,rfl⟩

instance : (sumToPositive (I := I) (χ := χ) (τ := τ)).Faithful where
  map_injective := fun h => h

instance : (sumToPositive (I := I) (χ := χ) (τ := τ)).EssSurj where
  mem_essImage M := by
    let U : Mat_ (Object D) := ⟨M.ι, fun i => ⟨erase ((M.X i).word.head :: (M.X i).word.tail)⟩⟩
    refine ⟨U, ⟨permuteIso (Equiv.refl M.ι) (fun i => ?_)⟩⟩
    exact (eraseIso D (M.X i).word).symm

instance : (sumToPositive (I := I) (χ := χ) (τ := τ)).IsEquivalence where

variable (I χ τ)

/-- The underlying additive equivalence for monoids on the actual reduced
words. Only the representative used to evaluate the empty word is nonempty. -/
noncomputable def evaluationEquivalence :
    Mat_ (Object D) ≌ ChannelFamily (Option S) k :=
  (sumToPositive (I := I) (χ := χ) (τ := τ)).asEquivalence.trans
    (additiveEvaluationEquivalence I χ τ hτ)

end TYSemigroups.Diagram.ErasedWord
