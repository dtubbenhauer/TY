import TYSemigroups.GraftedRotation
import TYSemigroups.Rotation

/-! # Propagation of a change of tree along a chain of rotations -/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

def projectionSpan (T : FreeMagma (Option S)) (a : Option S) :
    Submodule k (Hom R (fusionWord T) (Word.one a)) :=
  Submodule.span k (Set.range fun p : FusionProjection I T a => p.project R)

theorem project_mem_span {T : FreeMagma (Option S)} {a : Option S} (p : FusionProjection I T a) :
    p.project R ∈ projectionSpan R T a := Submodule.subset_span ⟨p, rfl⟩

/-- A boundary-aware inclusion of all fusion projection spans, expressed on generators. -/
def SpansTo (U V : FreeMagma (Option S)) : Prop :=
  ∃ h : fusionWord U = fusionWord V, ∀ {a} (p : FusionProjection I U a),
    castQ h rfl (p.project R) ∈ projectionSpan R V a

private theorem map_span_le_of_images {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {J : Type*} (v : J → M) (F : M →ₗ[k] N)
    (P : Submodule k N) (h : ∀ i, F (v i) ∈ P) :
    Submodule.span k (Set.range v) ≤ P.comap F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

private theorem cast_compose {U V W X : Word S} (h : U = V) (j : V = W) (f : Hom R U X) :
    castQ j rfl (castQ h rfl f) = castQ (h.trans j) rfl f := by cases h; cases j; rfl

private theorem spansTo_refl (U : FreeMagma (Option S)) : SpansTo R U U :=
  ⟨rfl, fun p => project_mem_span R p⟩

private theorem spansTo_trans {U V W : FreeMagma (Option S)} (h₁ : SpansTo R U V)
    (h₂ : SpansTo R V W) : SpansTo R U W := by
  obtain ⟨hu, hp⟩ := h₁
  obtain ⟨hv, hq⟩ := h₂
  refine ⟨hu.trans hv, fun {a} p => ?_⟩
  rw [← cast_compose R hu hv]
  exact map_span_le_of_images (fun q : FusionProjection I V a => q.project R)
    (castQ hv rfl).toLinearMap (projectionSpan R W a) hq (hp p)

private theorem cast_graft_left {U V U' B B' Y : Word S} (h : U = U')
    (p : Hom R U B) (q : Hom R V B') (z : Hom R (B.append B') Y) :
    castQ (congrArg (fun a => a.append V) h) rfl (compQ R (tensorQ R p q) z) =
      compQ R (tensorQ R (castQ h rfl p) q) z := by cases h; rfl

private theorem cast_graft_right {U V V' B B' Y : Word S} (h : V = V')
    (p : Hom R U B) (q : Hom R V B') (z : Hom R (B.append B') Y) :
    castQ (congrArg (fun a => U.append a) h) rfl (compQ R (tensorQ R p q) z) =
      compQ R (tensorQ R p (castQ h rfl q)) z := by cases h; rfl

private theorem spansTo_inLeft {U V : FreeMagma (Option S)} (h : SpansTo R U V)
    (W : FreeMagma (Option S)) : SpansTo R (U * W) (V * W) := by
  obtain ⟨hw, hp⟩ := h
  refine ⟨congrArg (fun w => w.append (fusionWord W)) hw, fun {a} p => ?_⟩
  cases p with
  | @join _ _ x y p q z =>
    change castQ _ rfl (compQ R (tensorQ R (p.project R) (q.project R)) (ofRaw R (Raw.proj x y z))) ∈ _
    erw [cast_graft_left R hw (p.project R) (q.project R) (ofRaw R (Raw.proj x y z))]
    let F := ((compQ R).flip (ofRaw R (Raw.proj x y z))).comp
      ((tensorQ R).flip (q.project R) : Hom R (fusionWord V) (.one x) →ₗ[k] _)
    exact map_span_le_of_images (fun u : FusionProjection I V x => u.project R) F
      (projectionSpan R (V * W) z.val) (fun u => project_mem_span R (u.join q z)) (hp p)

private theorem spansTo_inRight {U V : FreeMagma (Option S)} (h : SpansTo R U V)
    (W : FreeMagma (Option S)) : SpansTo R (W * U) (W * V) := by
  obtain ⟨hw, hp⟩ := h
  refine ⟨congrArg (fun w => (fusionWord W).append w) hw, fun {a} p => ?_⟩
  cases p with
  | @join _ _ x y p q z =>
    change castQ _ rfl (compQ R (tensorQ R (p.project R) (q.project R)) (ofRaw R (Raw.proj x y z))) ∈ _
    erw [cast_graft_right R hw (p.project R) (q.project R) (ofRaw R (Raw.proj x y z))]
    let F := ((compQ R).flip (ofRaw R (Raw.proj x y z))).comp
      (tensorQ R (p.project R) : Hom R (fusionWord V) (.one y) →ₗ[k] _)
    exact map_span_le_of_images (fun v : FusionProjection I V y => v.project R) F
      (projectionSpan R (W * V) z.val) (fun v => project_mem_span R (p.join v z)) (hp q)

/-- Replace the semigroup of nonempty words by mathlib's head-and-tail representation. -/
private def freeWord (W : Word S) : FreeSemigroup (Option S) := ⟨W.head, W.tail⟩

omit [Semigroup S] in
private theorem freeWord_fusionWord (T : FreeMagma (Option S)) :
    freeWord (fusionWord T) = FreeMagma.toFreeSemigroup T := by
  induction T using FreeMagma.rec with
  | of => rfl
  | mul l r hl hr =>
    change freeWord (fusionWord l) * freeWord (fusionWord r) = _
    rw [hl, hr, FreeMagma.mul_eq, map_mul]

/-- Rotations at the root, in both directions, suffice for every nested change
of tree of any length. Neither source span equality nor independence is assumed. -/
theorem spansTo_of_rootRotations
    (root : ∀ U V W : FreeMagma (Option S),
      SpansTo R ((U * V) * W) (U * (V * W)) ∧ SpansTo R (U * (V * W)) ((U * V) * W))
    {T T' : FreeMagma (Option S)} (hw : fusionWord T = fusionWord T') : SpansTo R T T' := by
  have single {P Q : FreeMagma (Option S)} (h : FusionTree.Rotation P Q) :
      SpansTo R P Q ∧ SpansTo R Q P := by
    induction h with
    | root => exact root _ _ _
    | inLeft _ W ih => exact ⟨spansTo_inLeft R ih.1 W, spansTo_inLeft R ih.2 W⟩
    | inRight W _ ih => exact ⟨spansTo_inRight R ih.1 W, spansTo_inRight R ih.2 W⟩
  have word := congrArg freeWord hw
  rw [freeWord_fusionWord, freeWord_fusionWord] at word
  have chain := FusionTree.rotations_iff_word_eq.mpr word
  suffices SpansTo R T T' ∧ SpansTo R T' T from this.1
  clear word hw
  induction chain with
  | rel _ _ h => exact single h
  | refl x => exact ⟨spansTo_refl R x, spansTo_refl R x⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih ij => exact ⟨spansTo_trans R ih.1 ij.1, spansTo_trans R ij.2 ih.2⟩

end TYSemigroups.Diagram.FusionProjection
