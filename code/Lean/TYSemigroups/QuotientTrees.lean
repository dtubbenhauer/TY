import TYSemigroups.DiagramTensor
import Mathlib.Algebra.Free

/-!
# Labelled trees as diagrams in the presented Hom-spaces

A label of a bracketing chooses an allowed output at each vertex.
Its projection and inclusion are actual composites of generating diagrams.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- The ordered boundary, retaining original semigroup labels. -/
def fusionWord : FreeMagma (Option S) → Word S
  | .of a => Word.one a
  | .mul l r => (fusionWord l).append (fusionWord r)

/-- An admissible labelling of a bracketed boundary with specified root. -/
inductive FusionProjection (I : GroupIdeal A S) : FreeMagma (Option S) → Option S → Type _ where
  | leaf (a : Option S) : FusionProjection I (.of a) a
  | join {l r x y} (p : FusionProjection I l x) (q : FusionProjection I r y)
      (z : outputs I x y) : FusionProjection I (.mul l r) z.val

namespace FusionProjection

/-- Read the tree from its ordered leaves to its root. -/
noncomputable def project {T : FreeMagma (Option S)} {a : Option S} :
    FusionProjection I T a → Hom R (fusionWord T) (Word.one a)
  | .leaf a => ofRaw R (Raw.id (.one a))
  | .join p q z => compQ R (tensorQ R (project p) (project q)) (ofRaw R (Raw.proj _ _ z))

/-- Read the same tree backwards, including each ordered pair of branches. -/
noncomputable def includeTree {T : FreeMagma (Option S)} {a : Option S} :
    FusionProjection I T a → Hom R (Word.one a) (fusionWord T)
  | .leaf a => ofRaw R (Raw.id (.one a))
  | .join p q z => compQ R (ofRaw R (Raw.incl _ _ z)) (tensorQ R (includeTree p) (includeTree q))

/-- Cancellation of a fixed labelled tree in the quotient. -/
@[simp] theorem cancel {T : FreeMagma (Option S)} {a : Option S} (p : FusionProjection I T a) :
    compQ R (p.includeTree R) (p.project R) = ofRaw R (Raw.id (Word.one a)) := by
  induction p with
  | leaf => exact compQ_id_left ..
  | @join l r x y p q z hp hq =>
    change compQ R
      (compQ R (ofRaw R (Raw.incl x y z)) (tensorQ R (p.includeTree R) (q.includeTree R)))
      (compQ R (tensorQ R (p.project R) (q.project R)) (ofRaw R (Raw.proj x y z))) = _
    have hid : tensorQ R (ofRaw R (Raw.id (.one x))) (ofRaw R (Raw.id (.one y))) =
        ofRaw R (Raw.id ((Word.one x).append (.one y))) := by
      rw [tensorQ_ofRaw]
      exact law_eq R (.tensor_id _ _)
    rw [compQ_assoc, ← compQ_assoc R (tensorQ R (p.includeTree R) (q.includeTree R)),
      ← tensorQ_interchange, hp, hq, hid, compQ_id_left, vertex_cancel]

end FusionProjection
end TYSemigroups.Diagram
