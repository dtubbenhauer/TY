import TYSemigroups.PositiveSemigroupal
import TYSemigroups.AdditivePentagon

/-! The semigroupal structure on formal sums of diagram words. -/
open CategoryTheory
namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

noncomputable def additiveSemigroupal : Semigroupal (DiagramSum R) where
  tensor := sumTensorObj R
  tensorMap := sumTensorMap R
  tensor_id := sumTensorMap_id R
  tensor_comp a b c d := sumTensorMap_comp R a c b d
  assocIso := sumAssociator R
  assoc_natural f g h := (sumAssociator_natural R f g h).symm
  pentagon := sumAssociator_pentagon R

end TYSemigroups.Diagram
