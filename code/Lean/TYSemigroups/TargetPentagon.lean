import TYSemigroups.DirectSumCoherence
import TYSemigroups.AdditivePentagon
import TYSemigroups.PentagonTransfer

/-! Pentagon for the specified §5A associator on all finite graded objects. -/

open CategoryTheory
namespace TYSemigroups.Diagram

universe u
variable {A : Type*} {S : Type u} {k : Type*} [CommGroup A] [Semigroup S]
    [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- The binary tensor functor on the ambient-root-graded target. -/
noncomputable def familyTensorFunctor : (ChannelFamily.{u} (Option S) k × ChannelFamily.{u} (Option S) k) ⥤ ChannelFamily.{u} (Option S) k where
  obj X := familyTensor I X.1 X.2
  map f := familyTensorMap I f.1 f.2
  map_id X := familyTensorMap_id I X.1 X.2
  map_comp f g := familyTensorMap_comp I f.1 f.2 g.1 g.2

/-- Every field of the comparison used for the pentagon comes from the
constructed tensor and the additive evaluation. -/
private noncomputable def comparisonData : PentagonTransfer.Data (DiagramSum D) (ChannelFamily.{u} (Option S) k) where
  source := sumTensorFunctor D
  target := familyTensorFunctor (k := k) I
  eval := additiveEvaluation I χ τ hτ
  α := sumAssociator D
  β := familyAssociator I χ hτ
  μ := sumTensorComparison I χ hτ
  natural := familyAssociator_natural I χ hτ
  tensor_natural f g := (sumTensorComparison_natural I χ hτ f g).symm
  coherent := sumTensorComparison_assoc I χ hτ

/-- The pentagon for the actual target morphisms, for arbitrary graded
families. No choice of coherence witness is an input. -/
theorem familyAssociator_pentagon (W X Y Z : ChannelFamily.{u} (Option S) k) :
    familyTensorMap I (familyAssociator I χ hτ W X Y).hom (𝟙 Z) ≫
        (familyAssociator I χ hτ W (familyTensor I X Y) Z).hom ≫
        familyTensorMap I (𝟙 W) (familyAssociator I χ hτ X Y Z).hom =
      (familyAssociator I χ hτ (familyTensor I W X) Y Z).hom ≫
        (familyAssociator I χ hτ W X (familyTensor I Y Z)).hom := by
  let P := comparisonData I χ hτ
  letI : P.eval.EssSurj := additiveEvaluation_essSurj I χ τ hτ
  exact PentagonTransfer.pentagon P (sumAssociator_pentagon D) W X Y Z

end TYSemigroups.Diagram
