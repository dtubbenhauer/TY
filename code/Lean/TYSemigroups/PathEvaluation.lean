import TYSemigroups.PathFusion
import TYSemigroups.PathInterpretation
import TYSemigroups.PathRecoupling

/-!
# Regular evaluation of the presented nonempty-word calculus

Ambient labels index the generators. Projecting black labels to the group ideal
gives a right-comb action on paths between two local endpoint labels. An entry
of a two-vertex fusion tree is a product of two inverse associator coefficients;
the component pentagon with a fourth spectator identifies the two ways to fuse.
-/
namespace TYSemigroups.Diagram

open PathRecoupling

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)

/-- Read one coefficient of the evaluated linear combination of diagrams. -/
noncomputable def pathEntry : EntryFamily (k := k) I :=
  fun o q v p =>
    { toFun := fun d => (pathInterpretation I χ τ).onLinear d o q v p
      map_add' := fun d e => by rw [map_add]; rfl
      map_smul' := fun c d => by rw [map_smul]; rfl }

/-- The path computation on each triple matches the left and right kernel
contractions in the spectator pentagon. -/
theorem path_fusionEntries : FusionEntries I χ τ (pathEntry I χ τ) where
  left x y z t e o q v p he ht := by
    change (pathInterpretation I χ τ).onLinear (atom k (leftFusion I x y z e t he ht)) o q v p = _
    rw [Interpretation.onLinear_atom]
    exact PathTensor.leftFusion_entry χ τ _ _ _ _ _ o q v p
  right x y z t h o q v p hh ht := by
    change (pathInterpretation I χ τ).onLinear (atom k (rightFusion I x y z h t hh ht)) o q v p = _
    rw [Interpretation.onLinear_atom]
    exact PathTensor.rightFusion_entry χ τ _ _ _ _ _ o q v p

/-- Every planar relation and each of the eight TY fusion relations is
satisfied by these explicit path matrices, for arbitrary nonempty words. -/
theorem path_respects (hτ : (Fintype.card A : k) * τ^2 = 1) :
    (pathInterpretation I χ τ).Respects (globalRelations I χ τ) := by
  classical
  apply path_respects_of_extra I χ τ hτ
  intro U V f g h
  funext o q v p
  exact PathRecoupling.respects I χ τ (pathEntry I χ τ) hτ (path_fusionEntries I χ τ) h o q v p

/-- The resulting linear evaluation on Hom-spaces of the actual presentation. -/
noncomputable def regularEvaluation (hτ : (Fintype.card A : k) * τ^2 = 1) (U V : Word S) :
    GlobalHom I χ τ U V →ₗ[k] PathTensor.Hom k (localWord I U) (localWord I V) :=
  (pathInterpretation I χ τ).descend (path_respects I χ τ hτ) U V

/-- The edge from the unit spectator to the given local label. -/
def unitSpectatorEdge (x : Option A) : PathTensor.Path [x] x (some 1) :=
  PathTensor.edge (by cases x <;> simp [VertexGauge.RawCoefficients.admissible])

/-- Every single strand survives in the presented category. The exterior root is its
projected label, and we read the regular action on the unique unit-spectator edge. -/
theorem strand_identity_ne_zero (hτ : (Fintype.card A : k) * τ^2 = 1) (x : Option S) :
    ofRaw (globalRelations I χ τ) (Raw.id (Word.one x)) ≠ 0 := by
  classical
  intro hz
  let o := localLabel I x
  let p := unitSpectatorEdge o
  have h := congrArg (fun f => regularEvaluation I χ τ hτ (Word.one x) (Word.one x) f
    o (some 1) p p) hz
  simp only [map_zero, regularEvaluation, Interpretation.descend_ofRaw] at h
  change PathTensor.identity k _ o (some 1) p p = 0 at h
  simp [PathTensor.identity, Matrix.one_apply] at h

end TYSemigroups.Diagram
