import TYSemigroups.DiagramSemigroupal
import TYSemigroups.TargetPentagon

/-! Theorem 5D.3 for a finite semigroup, with no ambient unit assumption. -/
open CategoryTheory
namespace TYSemigroups.Diagram

universe u
variable {A : Type*} {S : Type u} {k : Type*} [CommGroup A] [Semigroup S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- The graded target uses the summandwise tensor and the normalized TY
associator on each simple triple, extended over its exterior multiplicities. -/
noncomputable def channelSemigroupal : Semigroupal (ChannelFamily.{u} (Option S) k) where
  tensor := familyTensor I
  tensorMap := familyTensorMap I
  tensor_id := familyTensorMap_id I
  tensor_comp := familyTensorMap_comp I
  assocIso := familyAssociator I χ hτ
  assoc_natural := familyAssociator_natural I χ hτ
  pentagon := familyAssociator_pentagon I χ hτ

/-- Strong semigroupal evaluation of the presented positive-word category. -/
noncomputable def wordEvaluationSemigroupal :
    (wordSemigroupal D).Comparison (channelSemigroupal I χ hτ) (fixedBlockFunctor I χ τ hτ) where
  μ := fixedTensorIso I χ hτ
  natural := fixedTensorIso_natural I χ hτ
  assoc := fixedTensorIso_assoc I χ hτ

/-- The equivalence of Theorem 5D.3 with its invertible tensor comparison.
The source objects are finite formal sums of nonempty diagram words. -/
noncomputable def treeBasisSemigroupalEquivalence :
    (additiveSemigroupal D).Equivalence (channelSemigroupal I χ hτ) where
  underlying := additiveEvaluationEquivalence I χ τ hτ
  comparison := {
    μ := sumTensorComparison I χ hτ
    natural := sumTensorComparison_natural I χ hτ
    assoc := sumTensorComparison_assoc I χ hτ }

end TYSemigroups.Diagram
