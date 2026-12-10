import TYSemigroups.PivotalTrace
import TYSemigroups.PivotalDoubleFunctor
import TYSemigroups.EmbeddedLocalRigidity

/-! The local closure in the ambient positive-word presentation. The full
local subcategory includes arbitrary finite sums and all their isomorphic
representatives. Its tensor unit is the singleton strand labelled by the
identity of the group ideal. No global monoid unit is required. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.IdealRelabelling

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
    [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "F" => sumInclusion I χ hτ
local notation "C" => LocalImage I χ hτ
local notation "D" => globalRelations I χ τ
/-- The singleton sum of the ambient strand indexed by the local unit. -/
abbrev closureBoundary := (Mat_.embedding (Object D)).obj ⟨.one (some I.localUnit)⟩
local notation "E" => closureBoundary I χ (τ := τ)
noncomputable local instance ambientPivotalTraceMonoidalCategory : MonoidalCategory C := localMonoidal I χ hτ
noncomputable local instance ambientPivotalTraceRigidCategory : RigidCategory C := embeddedLocalRigid I χ hτ

/-- Close an endomorphism of a local diagram sum on the right, viewing the
result as an ambient diagram from the ideal identity strand to itself. -/
noncomputable def ambientRightTrace (j : 𝟭 C ≅ Pivotal.doubleDual C) {X : C}
    (f : X.obj ⟶ X.obj) : E ⟶ E :=
  (F).essImage.ι.map (PivotalTrace.right (j.app X) ((F).essImage.ι.preimage f))

/-- Left local closure, with the same explicit ambient boundary. -/
noncomputable def ambientLeftTrace (j : 𝟭 C ≅ Pivotal.doubleDual C) {X : C}
    (f : X.obj ⟶ X.obj) : E ⟶ E :=
  (F).essImage.ι.map (PivotalTrace.left (j.app X) ((F).essImage.ι.preimage f))

theorem ambientRightTrace_map (j : 𝟭 C ≅ Pivotal.doubleDual C) {X : C} (f : X ⟶ X) :
    ambientRightTrace I χ hτ j ((F).essImage.ι.map f) =
      (F).essImage.ι.map (PivotalTrace.right (j.app X) f) := by
  simp only [ambientRightTrace, Functor.preimage_map]

theorem ambientLeftTrace_map (j : 𝟭 C ≅ Pivotal.doubleDual C) {X : C} (f : X ⟶ X) :
    ambientLeftTrace I χ hτ j ((F).essImage.ι.map f) =
      (F).essImage.ι.map (PivotalTrace.left (j.app X) f) := by
  simp only [ambientLeftTrace, Functor.preimage_map]

end TYSemigroups.Diagram.IdealRelabelling
