import TYSemigroups.ErasedMonoidalEquivalence
import TYSemigroups.ErasedSumAssociativity
import TYSemigroups.ErasedSumUnitors

/-! The structural isomorphisms of the monoidal diagram category on reduced
words are the canonical permutations of summands with reassociation or deletion
of the empty list on the indicated boundary. -/

open CategoryTheory
open scoped MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- The source associator simply reparents the summand indices and words. -/
theorem monoidal_associator_eq (L M N : Mat_ (Object D)) :
    letI := additiveMonoidalCategory I χ hτ
    (α_ L M N) = sumAssociator D L M N :=
  Iso.ext (associator_identified I χ hτ L M N _ (sumComparison_assoc I χ hτ L M N))

/-- The source left unitor drops the singleton index and the initial empty word. -/
theorem monoidal_leftUnitor_eq (M : Mat_ (Object D)) :
    letI := additiveMonoidalCategory I χ hτ
    (λ_ M) = sumLeftUnitor I χ τ M :=
  Iso.ext (leftUnitor_identified I χ hτ M _ (sumLeftUnitor_image I χ hτ M))

/-- The source right unitor drops the singleton index and the final empty word. -/
theorem monoidal_rightUnitor_eq (M : Mat_ (Object D)) :
    letI := additiveMonoidalCategory I χ hτ
    (ρ_ M) = sumRightUnitor I χ τ M :=
  Iso.ext (rightUnitor_identified I χ hτ M _ (sumRightUnitor_image I χ hτ M))

end TYSemigroups.Diagram.ErasedWord
