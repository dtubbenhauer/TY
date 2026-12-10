import TYSemigroups.MixedAbsorption
import TYSemigroups.FixedTreeBasis

/-! # Tree bases after absorption

In the last sentence of the proof of Proposition 5E.3 each boundary reduces
to its black product or to a power of the red object. Transporting the tree
pairs gives a basis of diagrams on the original words, including the cases
with just one pure black boundary.
-/

open CategoryTheory
namespace TYSemigroups.Diagram

variable {S : Type*} [Semigroup S]

/-- Canonical reduced boundary for the dimension calculation on nonempty words. -/
def Word.mixedNormalForm (W : Word S) : Word S :=
  match h : W.blackProduct with
  | some a => .one (some a)
  | none => redPower W.redCount (W.blackProduct_eq_none_iff.mp h)

section Fusion
variable {A k : Type*} [Group A] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- Use all-black fusion or the prescribed mixed-word absorption, according
to the boundary. -/
noncomputable def mixedNormalFormIso (W : Word S) :
    Object.mk (R := R) W ≅ Object.mk (R := R) W.mixedNormalForm := by
  unfold Word.mixedNormalForm
  split
  · exact blackWordFusion R W _ ‹_›
  · exact mixedWordAbsorption R W _

end Fusion

variable {A k : Type*} [CommGroup A] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ

/-- Transport the tree-pair basis from the two normalized boundaries through
the diagrammatic fusion and absorption isomorphisms. -/
noncomputable def absorbedTreeBasis (U V : Word S) :
    Basis (FixedPairs I χ τ U.mixedNormalForm V.mixedNormalForm) k (Hom D U V) :=
  (fixedTreeBasis I χ τ hτ _ _).map
    (CategoryTheory.Linear.homCongr k (mixedNormalFormIso D U) (mixedNormalFormIso D V)).symm

/-- With traversal-order composition, first fuse or absorb the source, apply
the tree-pair matrix unit, and then split back out to the target. -/
@[simp] theorem absorbedTreeBasis_apply (U V : Word S)
    (p : FixedPairs I χ τ U.mixedNormalForm V.mixedNormalForm) :
    absorbedTreeBasis I χ τ hτ U V p = compQ D (mixedNormalFormIso D U).hom
      (compQ D (fixedPairMap I χ τ _ _ p) (mixedNormalFormIso D V).inv) := by
  rw [absorbedTreeBasis, Basis.map_apply, fixedTreeBasis_apply]
  rfl

end TYSemigroups.Diagram
