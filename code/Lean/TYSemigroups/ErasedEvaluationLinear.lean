import TYSemigroups.ErasedEvaluation

/-! Linearity of Theorem 5D.3 on finite sums of unit-erased words. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)

instance sumToPositive_linear : (sumToPositive (I := I) (χ := χ) (τ := τ)).Linear k where
  map_smul _ _ := rfl

/-- The forward functor of the monoidal equivalence is k-linear, including
entries with an empty boundary. -/
instance evaluationEquivalence_linear : (evaluationEquivalence I χ τ hτ).functor.Linear k := by
  change ((sumToPositive (I := I) (χ := χ) (τ := τ)) ⋙ additiveEvaluation I χ τ hτ).Linear k
  infer_instance

end TYSemigroups.Diagram.ErasedWord
