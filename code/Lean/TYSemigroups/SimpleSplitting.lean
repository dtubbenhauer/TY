import TYSemigroups.SimpleAssociator

/-! The two trivalent inclusions belonging to a simple triple. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

private theorem fork_incl {x y : Option S} (e : outputs I x y) :
    ((FusionProjection.leaf x).join (.leaf y) e).includeTree D = ofRaw D (Raw.incl x y e) := by
  change compQ D _ (tensorQ D (ofRaw D (Raw.id (.one x))) (ofRaw D (Raw.id (.one y)))) = _
  rw [tensorQ_ofRaw, show ofRaw D ((Raw.id (.one x)).tensor (Raw.id (.one y))) =
    ofRaw D (Raw.id ((Word.one x).append (.one y))) from law_eq D (.tensor_id ..), compQ_id_right]

theorem leftChannelTree_include (x y z t : Option S) (e : LeftChannel I x y z t) :
    (leftChannelTree I x y z t e).includeTree D =
    compQ D (ofRaw D (Raw.incl e.1.1 z ⟨t,e.2⟩))
      (tensorQ D (ofRaw D (Raw.incl x y e.1)) (ofRaw D (Raw.id (.one z)))) := by
  change compQ D _ (tensorQ D (((FusionProjection.leaf x).join (.leaf y) e.1).includeTree D) _) = _
  rw [fork_incl]
  rfl

theorem rightChannelTree_include (x y z t : Option S) (f : RightChannel I x y z t) :
    (rightChannelTree I x y z t f).includeTree D =
    compQ D (ofRaw D (Raw.incl x f.1.1 ⟨t,f.2⟩))
      (tensorQ D (ofRaw D (Raw.id (.one x))) (ofRaw D (Raw.incl y z f.1))) := by
  change compQ D _ (tensorQ D _ (((FusionProjection.leaf y).join (.leaf z) f.1).includeTree D)) = _
  rw [fork_incl]
  rfl

end TYSemigroups.Diagram
