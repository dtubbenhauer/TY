import TYSemigroups.MonomialComponents
import TYSemigroups.SimpleAssociator

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- All seven triples with a black input have exactly the §5A forward
component at their admissible intermediate labels. -/
theorem simpleAssociator_black (x y z t : Option S) (l : LeftChannel I x y z t)
    (r : RightChannel I x y z t) (h : x.isSome ∨ y.isSome ∨ z.isSome) :
    simpleAssociator I χ hτ x y z t (Finsupp.single l 1) r =
      ChannelKernels.forward χ τ (localLabel I x) (localLabel I y) (localLabel I z)
        (localLabel I t) (localLabel I l.val.val) (localLabel I r.val.val) := by
  have ov := simpleAssociator_overlap I χ hτ x y z t l r
  rw [rightRow_eq_forward_smul I χ τ x y z t l r h, map_smul,
    ← leftChannelTree_project I χ, FusionProjection.cancel] at ov
  exact smul_left_injective k (strand_identity_ne_zero I χ τ hτ t) ov.symm

end TYSemigroups.Diagram
