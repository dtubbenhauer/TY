import TYSemigroups.Evaluation
import TYSemigroups.PathVertices

/-! The right regular path interpretation of ambient diagrams. The tensor on
local words uses the canonical equality induced by concatenating boundaries. -/

namespace TYSemigroups.Diagram

open PathTensor

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)

/-- The original ambient words still index distinct spaces; their edges are
labelled by the local retraction. -/
abbrev PathHom (U V : Word S) := PathTensor.Hom k (localWord I U) (localWord I V)

private def castLinear {a b c d : List (Option A)} (e : a = b) (f : c = d) :
    PathTensor.Hom k a c →ₗ[k] PathTensor.Hom k b d := by
  cases e; cases f; exact LinearMap.id

omit [Fintype A] in
theorem castLinear_apply {a b c d : List (Option A)} (e : a = b) (f : c = d)
    (x : PathTensor.Hom k a c) : castLinear e f x = castHom e f x := by cases e; cases f; rfl

/-- Actual finite path matrices for the diagrams' generators and operations. -/
noncomputable def pathInterpretation : Interpretation I k (PathHom (k := k) I) where
  identity U := PathTensor.identity k (localWord I U)
  project x y t := PathTensor.project χ τ (localLabel I x) (localLabel I y) (localLabel I t.val)
  includeVertex x y t := PathTensor.includeChannel χ τ (localLabel I x) (localLabel I y) (localLabel I t.val)
  stack := PathTensor.stack
  juxtapose {U V U' V'} := PathTensor.juxtapose.compr₂
    (castLinear (localWord_append I U U').symm (localWord_append I V V').symm)

omit [Fintype A] [Field k] in
private theorem cast_trans {a b c d e f : List (Option A)}
    (h₁ : a = b) (h₂ : c = d) (g₁ : b = e) (g₂ : d = f) (x : PathTensor.Hom k a c) :
    castHom g₁ g₂ (castHom h₁ h₂ x) = castHom (h₁.trans g₁) (h₂.trans g₂) x := by
  cases h₁; cases h₂; cases g₁; cases g₂; rfl

omit [Fintype A] in
private theorem tensor_cast {a a' b b' c c' d d' : List (Option A)}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (f : PathTensor.Hom k a b) (g : PathTensor.Hom k c d) :
    PathTensor.tensor (castHom ha hb f) (castHom hc hd g) =
      castHom (congrArg₂ List.append ha hc) (congrArg₂ List.append hb hd) (PathTensor.tensor f g) := by
  cases ha; cases hb; cases hc; cases hd; rfl

omit [Fintype A] in
private theorem tensor_cast_left {a a' b b' c d : List (Option A)} (ha : a = a') (hb : b = b')
    (f : PathTensor.Hom k a b) (g : PathTensor.Hom k c d) :
    PathTensor.tensor (castHom ha hb f) g =
      castHom (congrArg (· ++ c) ha) (congrArg (· ++ d) hb) (PathTensor.tensor f g) :=
  tensor_cast ha hb rfl rfl f g

omit [Fintype A] in
private theorem tensor_cast_right {a b c c' d d' : List (Option A)} (hc : c = c') (hd : d = d')
    (f : PathTensor.Hom k a b) (g : PathTensor.Hom k c d) :
    PathTensor.tensor f (castHom hc hd g) =
      castHom (congrArg (a ++ ·) hc) (congrArg (b ++ ·) hd) (PathTensor.tensor f g) :=
  tensor_cast rfl rfl hc hd f g

private theorem comp_cast {a a' b b' c c' : List (Option A)} (ha : a = a') (hb : b = b')
    (hc : c = c') (f : PathTensor.Hom k a b) (g : PathTensor.Hom k b c) :
    PathTensor.comp (castHom ha hb f) (castHom hb hc g) = castHom ha hc (PathTensor.comp f g) := by
  cases ha; cases hb; cases hc; rfl

omit [Fintype A] in
private theorem id_cast {a b : List (Option A)} (h : a = b) :
    castHom h h (PathTensor.identity k a) = PathTensor.identity k b := by cases h; rfl

private theorem onRaw_cast {U V U' V' : Word S} (hu : U = U') (hv : V = V') (r : Raw I U V) :
    (pathInterpretation I χ τ).onRaw (r.cast hu hv) =
      castHom (congrArg (localWord I) hu) (congrArg (localWord I) hv)
        ((pathInterpretation I χ τ).onRaw r) := by cases hu; cases hv; rfl

/-- Entry-free description of the interpretation on a tensor of raw diagrams. -/
theorem path_onRaw_tensor {U V U' V' : Word S} (r : Raw I U V) (s : Raw I U' V') :
    (pathInterpretation I χ τ).onRaw (r.tensor s) =
      castHom (localWord_append I U U').symm (localWord_append I V V').symm
        (PathTensor.tensor ((pathInterpretation I χ τ).onRaw r) ((pathInterpretation I χ τ).onRaw s)) :=
  castLinear_apply _ _ _

private theorem path_onRaw_comp {U V W : Word S} (r : Raw I U V) (s : Raw I V W) :
    (pathInterpretation I χ τ).onRaw (r.comp s) =
      PathTensor.comp ((pathInterpretation I χ τ).onRaw r) ((pathInterpretation I χ τ).onRaw s) := rfl

/-- Every planar and binary law holds for these matrices. Thus the only remaining
input for descent is verification of the specified extra relators themselves. -/
theorem path_respects_of_extra {R : Relations I k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (h : ∀ {U V} {f g : Linear (I := I) k U V}, R U V f g →
      (pathInterpretation I χ τ).onLinear f = (pathInterpretation I χ τ).onLinear g) :
    (pathInterpretation I χ τ).Respects R := by
  classical
  intro U V f g law
  cases law with
  | extra rel => exact h rel
  | id_comp f =>
    simp only [Interpretation.onLinear_atom, path_onRaw_comp]
    exact PathTensor.id_comp ((pathInterpretation I χ τ).onRaw f)
  | comp_id f =>
    simp only [Interpretation.onLinear_atom, path_onRaw_comp]
    exact PathTensor.comp_id ((pathInterpretation I χ τ).onRaw f)
  | comp_assoc f g h' => simp only [Interpretation.onLinear_atom, path_onRaw_comp, PathTensor.comp_assoc]
  | tensor_id U V =>
    simp only [Interpretation.onLinear_atom, path_onRaw_tensor]
    change castHom _ _ (PathTensor.tensor (PathTensor.identity k _) (PathTensor.identity k _)) = _
    rw [PathTensor.tensor_id, id_cast]
    rfl
  | interchange f g f' g' =>
    simp only [Interpretation.onLinear_atom, path_onRaw_tensor, path_onRaw_comp, comp_cast,
      PathTensor.interchange]
  | tensor_assoc f g h' =>
    simp only [Interpretation.onLinear_atom, onRaw_cast, path_onRaw_tensor]
    rw [tensor_cast_left, cast_trans, cast_trans, tensor_cast_right, cast_trans]
    conv_rhs => rw [← PathTensor.tensor_assoc, cast_trans]
  | cancel x y t =>
    simp only [Interpretation.onLinear_atom]
    funext o q v u
    change PathTensor.comp _ _ o q v u = PathTensor.identity k _ o q v u
    refine (PathTensor.include_project χ τ hτ _ _ _ _ ((outputEquiv I x y t).property)
      ((outputEquiv I x y t).property) o q v u).trans ?_
    have hvu : v = u := @Subsingleton.elim (Path [localLabel I t.val] o q) _ v u
    simp [PathTensor.identity, Matrix.one_apply, hvu]
  | orthogonal x y t d htd =>
    simp only [Interpretation.onLinear_atom, map_zero]
    funext o q v u
    change PathTensor.comp _ _ o q v u = 0
    refine (PathTensor.include_project χ τ hτ _ _ _ _ ((outputEquiv I x y t).property)
      ((outputEquiv I x y d).property) o q v u).trans ?_
    apply if_neg
    intro hd
    exact htd ((outputEquiv I x y).injective (Subtype.ext hd.symm))
  | complete x y =>
    simp only [map_sum, Interpretation.onLinear_atom]
    funext o q v u
    simpa only [Finset.sum_apply, Matrix.sum_apply] using
      PathTensor.ambient_vertex_total χ τ I hτ x y o q v u

end TYSemigroups.Diagram
