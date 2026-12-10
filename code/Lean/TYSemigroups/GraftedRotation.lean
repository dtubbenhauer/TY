import TYSemigroups.QuotientTrees
import TYSemigroups.RotationDiagrams

/-! # Rotation of a triple of projected subtrees in the source category -/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- Rebracketing a left graft separates the three incoming projections from
the two-vertex relation, with an explicit equality of boundary words. -/
theorem project_left_graft
    {U V W : FreeMagma (Option S)} {x y z : Option S}
    (p : FusionProjection I U x) (q : FusionProjection I V y) (r : FusionProjection I W z)
    (e : outputs I x y) (t : outputs I e.val z) :
    castQ (Word.append_assoc (fusionWord U) (fusionWord V) (fusionWord W)) rfl
      (((p.join q e).join r t).project R) =
    compQ R (graftThree (p.project R) (q.project R) (r.project R))
      (ofRaw R (leftFusion I x y z e.val t.val e.property t.property)) := by
  let idZ := ofRaw R (Raw.id (.one z))
  let P := tensorQ R (p.project R) (q.project R)
  let E := ofRaw R (Raw.proj x y e)
  let T := ofRaw R (Raw.proj e.val z t)
  have h :
      tensorQ R (compQ R P E) (r.project R) =
        compQ R (tensorQ R P (r.project R)) (tensorQ R E idZ) := by
    simpa only [idZ, compQ_id_right] using tensorQ_interchange P E (r.project R) idZ
  have changeBoundary {U₁ U₂ B V : Word S} (hU : U₁ = U₂) (f : Hom R U₁ B) (g : Hom R B V) :
      castQ hU rfl (compQ R f g) = compQ R (castQ hU rfl f) g := by cases hU; rfl
  change castQ _ rfl (compQ R (tensorQ R (compQ R P E) (r.project R)) T) = _
  rw [h, compQ_assoc, changeBoundary]
  have ht := tensorQ_assoc (p.project R) (q.project R) (r.project R)
  rw [show castQ (Word.append_assoc (fusionWord U) (fusionWord V) (fusionWord W)) rfl
    (tensorQ R P (r.project R)) = graftThree (p.project R) (q.project R) (r.project R) from ht]
  change compQ R _ (compQ R (tensorQ R E idZ) T) = _
  simp only [E, T, idZ, tensorQ_ofRaw, compQ_ofRaw, leftFusion]
  rfl

/-- The analogous factorization for the right graft has definitionally matching words. -/
theorem project_right_graft
    {U V W : FreeMagma (Option S)} {x y z : Option S}
    (p : FusionProjection I U x) (q : FusionProjection I V y) (r : FusionProjection I W z)
    (f : outputs I y z) (t : outputs I x f.val) :
    (p.join (q.join r f) t).project R =
    compQ R (graftThree (p.project R) (q.project R) (r.project R))
      (ofRaw R (rightFusion I x y z f.val t.val f.property t.property)) := by
  let idX := ofRaw R (Raw.id (.one x))
  let P := tensorQ R (q.project R) (r.project R)
  let F := ofRaw R (Raw.proj y z f)
  let T := ofRaw R (Raw.proj x f.val t)
  have h :
      tensorQ R (p.project R) (compQ R P F) =
        compQ R (tensorQ R (p.project R) P) (tensorQ R idX F) := by
    simpa only [idX, compQ_id_right] using tensorQ_interchange (p.project R) idX P F
  change compQ R (tensorQ R (p.project R) (compQ R P F)) T = _
  rw [h, compQ_assoc]
  simp only [F, T, idX, tensorQ_ofRaw, compQ_ofRaw, rightFusion]
  rfl

end TYSemigroups.Diagram.FusionProjection
