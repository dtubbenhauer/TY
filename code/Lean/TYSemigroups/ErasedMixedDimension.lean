import TYSemigroups.ErasedWordStatistics
import TYSemigroups.MixedHomDimension

/-! Proposition 5E.3 for all words in the monoid convention, including the empty word. -/
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

include hτ in
/-- The closed Hom-dimension formula of Proposition 5E.3 on reduced boundaries.
The black product of either empty boundary is the ambient monoid identity. -/
theorem mixedWord_finrank (U V : ErasedWord S) :
    Module.finrank k (Hom (globalRelations I χ τ) U V) =
      mixedHomDimension I (redCount U) (redCount V) (blackProduct U) (blackProduct V) := by
  simpa only [rep_redCount, rep_blackProduct] using
    Diagram.mixedWord_finrank I χ τ hτ (rep U) (rep V)

end TYSemigroups.Diagram.ErasedWord
