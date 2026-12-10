import TYSemigroups.MixedCombChannels
import TYSemigroups.FixedTreeBasis

/-! # The mixed-word Hom dimension

Proposition 5E.3 on positive words follows by evaluating the two factors in
the fixed-comb dimension formula (5D.4) at every common ambient root.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

include hτ in
/-- Proposition 5E.3 for the Hom-space of the presented diagram category.
Both boundaries are nonempty. The ambient semigroup can lack an identity. -/
theorem mixedWord_finrank (U V : Word S) :
    Module.finrank k (Hom (globalRelations I χ τ) U V) =
      mixedHomDimension I U.redCount V.redCount U.blackProduct V.blackProduct := by
  rw [fixedTreeDimension I χ τ hτ]
  simp_rw [fixedComb_channel_card]
  apply sum_mixedRootMultiplicity
  · intro hU hπ
    have h := U.blackProduct_eq_none_iff.mp hπ
    omega
  · intro hV hπ
    have h := V.blackProduct_eq_none_iff.mp hπ
    omega

end TYSemigroups.Diagram
