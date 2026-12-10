import TYSemigroups.BareRotation
import TYSemigroups.GraftSpan

/-! # Change of fusion tree for the nonempty-word presentation -/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ

/-- Lemma 5C.3 on fusion projections: for each root, any labelled tree on
the given word is a linear combination of projections in any other bracketing. -/
theorem project_mem_of_sameWord (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    {T T' : FreeMagma (Option S)} (h : fusionWord T = fusionWord T')
    {a : Option S} (p : FusionProjection I T a) :
    castQ h rfl (p.project D) ∈ projectionSpan D T' a :=
  project_mem_of_bare D (bareRotation_span I χ hτ) h p

end TYSemigroups.Diagram.FusionProjection
