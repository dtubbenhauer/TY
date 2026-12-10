import TYSemigroups.TreeChangeBasis
import TYSemigroups.ChannelKernels

/-! The associator on three simple objects, in splitting coordinates. The
right intermediate is the row, and the left intermediate is the column. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

abbrev leftShape (x y z : Option S) : FreeMagma (Option S) := (.of x * .of y) * .of z
abbrev rightShape (x y z : Option S) : FreeMagma (Option S) := .of x * (.of y * .of z)

/-- A binary-channel index is equivalently a full labelling of the left triple. -/
def leftChannelTree (x y z t : Option S) :
    LeftChannel I x y z t ≃ FusionProjection I (leftShape x y z) t where
  toFun l := ((FusionProjection.leaf x).join (.leaf y) l.1).join (.leaf z) ⟨t,l.2⟩
  invFun p := by
    cases p with
    | join p r h =>
      cases r
      cases p with
      | join p q e => cases p; cases q; exact ⟨e,h.2⟩
  left_inv _ := rfl
  right_inv p := by
    cases p with
    | join p r h =>
      cases r
      cases p with
      | join p q e => cases p; cases q; rfl

def rightChannelTree (x y z t : Option S) :
    RightChannel I x y z t ≃ FusionProjection I (rightShape x y z) t where
  toFun r := (FusionProjection.leaf x).join ((FusionProjection.leaf y).join (.leaf z) r.1) ⟨t,r.2⟩
  invFun p := by
    cases p with
    | join p q h =>
      cases p
      cases q with
      | join q r e => cases q; cases r; exact ⟨e,h.2⟩
  left_inv _ := rfl
  right_inv p := by
    cases p with
    | join p q h =>
      cases p
      cases q with
      | join q r e => cases q; cases r; rfl

/-- Associator on the multiplicity spaces at a root of a simple triple. -/
noncomputable def simpleAssociator (x y z t : Option S) :
    (LeftChannel I x y z t →₀ k) ≃ₗ[k] (RightChannel I x y z t →₀ k) :=
  (Finsupp.domLCongr (leftChannelTree I x y z t)).trans <|
    (FusionProjection.changeSplittingCoordinates I χ hτ (T := leftShape x y z)
      (T' := rightShape x y z) rfl t).trans (Finsupp.domLCongr (rightChannelTree I x y z t).symm)

/-- Realize a coordinate vector as the indicated sum of splitting diagrams. -/
noncomputable def realizeSplits (T : FreeMagma (Option S)) (t : Option S) :
    (FusionProjection I T t →₀ k) →ₗ[k] Hom D (.one t) (fusionWord T) :=
  Finsupp.linearCombination k (fun q => q.includeTree D)

@[simp] theorem realizeSplits_single (T : FreeMagma (Option S)) (t : Option S)
    (p : FusionProjection I T t) (a : k) :
    realizeSplits I χ (τ := τ) T t (Finsupp.single p a) = a • p.includeTree D := by
  classical
  simp [realizeSplits]

/-- Change of splitting coordinates preserves each realized vector. -/
theorem realizeSplits_change {T T' : FreeMagma (Option S)} (h : fusionWord T = fusionWord T')
    (t : Option S) (v : FusionProjection I T t →₀ k) :
    realizeSplits I χ (τ := τ) T' t (FusionProjection.changeSplittingCoordinates I χ hτ h t v) =
      castQ rfl h (realizeSplits I χ (τ := τ) T t v) := by
  let B := FusionProjection.inclusionBasis I χ hτ T' t
  have HB : realizeSplits I χ (τ := τ) T' t =
      (Submodule.subtype _).comp B.repr.symm.toLinearMap := by
    ext p
    simp only [Finsupp.lsingle_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, realizeSplits_single, one_smul]
    rw [← B.repr_self, LinearEquiv.symm_apply_apply]
    exact (Basis.span_apply ..).symm
  have H : (realizeSplits I χ (τ := τ) T' t).comp (FusionProjection.changeSplittingCoordinates I χ hτ h t).toLinearMap =
      (castQ rfl h).toLinearMap.comp (realizeSplits I χ (τ := τ) T t) := by
    ext p
    simp only [Finsupp.lsingle_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, realizeSplits_single, one_smul, HB]
    exact FusionProjection.changeSplittingCoordinates_realizes I χ hτ h p
  exact DFunLike.congr_fun H v

/-- Applying the associator and realizing the resulting right-hand splitting
trees recovers the left splitting tree, with no assumed recoupling identity. -/
theorem simpleAssociator_realizes (x y z t : Option S) (l : LeftChannel I x y z t) :
    realizeSplits I χ (τ := τ) (rightShape x y z) t
      (Finsupp.domLCongr (R := k) (rightChannelTree I x y z t)
        (simpleAssociator I χ hτ x y z t (Finsupp.single l 1))) =
      ((leftChannelTree I x y z t l).includeTree D) := by
  simp only [simpleAssociator, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  rw [← Finsupp.domLCongr_symm, LinearEquiv.apply_symm_apply, realizeSplits_change]
  simp [castQ]
  rfl

private theorem tensor_ids (U V : Word S) :
    tensorQ D (ofRaw D (Raw.id U)) (ofRaw D (Raw.id V)) = ofRaw D (Raw.id (U.append V)) := by
  rw [tensorQ_ofRaw]
  exact law_eq D (.tensor_id U V)

private theorem fork_proj {x y : Option S} (e : outputs I x y) :
    ((FusionProjection.leaf x).join (.leaf y) e).project D = ofRaw D (Raw.proj x y e) := by
  change compQ D (tensorQ D (ofRaw D (Raw.id (.one x))) (ofRaw D (Raw.id (.one y)))) _ = _
  rw [tensor_ids I χ, compQ_id_left]

theorem leftChannelTree_project (x y z t : Option S) (l : LeftChannel I x y z t) :
    (leftChannelTree I x y z t l).project D = leftRow D x y z t l := by
  change compQ D (tensorQ D (((FusionProjection.leaf x).join (.leaf y) l.1).project D)
    (ofRaw D (Raw.id (.one z)))) _ = _
  rw [fork_proj I χ, tensorQ_ofRaw, compQ_ofRaw]
  rfl

theorem rightChannelTree_project (x y z t : Option S) (r : RightChannel I x y z t) :
    (rightChannelTree I x y z t r).project D = rightRow D x y z t r := by
  change compQ D (tensorQ D (ofRaw D (Raw.id (.one x)))
    (((FusionProjection.leaf y).join (.leaf z) r.1).project D)) _ = _
  rw [fork_proj I χ, tensorQ_ofRaw, compQ_ofRaw]
  rfl

/-- Closing a linear combination of splits by one fixed tree projection reads
the coordinate of that projection's labelling. -/
theorem realizeSplits_project (T : FreeMagma (Option S)) (t : Option S)
    (v : FusionProjection I T t →₀ k) (p : FusionProjection I T t) :
    compQ D (realizeSplits I χ T t v) (p.project D) = v p • ofRaw D (Raw.id (.one t)) := by
  classical
  have H : ((compQ D).flip (p.project D)).comp (realizeSplits I χ T t) =
      (Finsupp.lapply p).smulRight (ofRaw D (Raw.id (.one t))) := by
    ext q
    simp only [Finsupp.lsingle_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      realizeSplits_single, one_smul, LinearMap.smulRight_apply, Finsupp.lapply_apply]
    by_cases eq : q = p
    · subst p; simp
    · rw [FusionProjection.orthogonal D q p (fun e => eq (by cases e; rfl))]
      simp [eq, Finsupp.single_apply, Ne.symm eq]
  exact DFunLike.congr_fun H v

/-- The associator entry is measured by the actual left inclusion followed
by the right projection. -/
theorem simpleAssociator_overlap (x y z t : Option S)
    (l : LeftChannel I x y z t) (r : RightChannel I x y z t) :
    compQ D ((leftChannelTree I x y z t l).includeTree D) (rightRow D x y z t r) =
      simpleAssociator I χ hτ x y z t (Finsupp.single l 1) r • ofRaw D (Raw.id (.one t)) := by
  rw [← simpleAssociator_realizes I χ hτ, ← rightChannelTree_project I χ]
  erw [realizeSplits_project I χ (τ := τ) (rightShape x y z) t _ (rightChannelTree I x y z t r)]
  simp [Finsupp.domLCongr_apply]

/-- The inverse associator coefficient is measured by reversing the two trees. -/
theorem simpleAssociator_inverse_overlap (x y z t : Option S)
    (l : LeftChannel I x y z t) (r : RightChannel I x y z t) :
    compQ D ((rightChannelTree I x y z t r).includeTree D) (leftRow D x y z t l) =
      (simpleAssociator I χ hτ x y z t).symm (Finsupp.single r 1) l • ofRaw D (Raw.id (.one t)) := by
  let α := simpleAssociator I χ hτ x y z t
  let gl := Finsupp.domLCongr (R := k) (M := k) (leftChannelTree I x y z t)
  let gr := Finsupp.domLCongr (R := k) (M := k) (rightChannelTree I x y z t)
  have H : (realizeSplits I χ (τ := τ) (leftShape x y z) t).comp gl.toLinearMap =
      ((realizeSplits I χ (τ := τ) (rightShape x y z) t).comp gr.toLinearMap).comp α.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro e
    apply LinearMap.ext_ring
    change realizeSplits I χ _ t (gl (Finsupp.single e 1)) = _
    rw [show gl (Finsupp.single e 1) = _ from Finsupp.domLCongr_single (leftChannelTree I x y z t) e (1:k),
      realizeSplits_single, one_smul]
    exact (simpleAssociator_realizes I χ hτ _ _ _ _ e).symm
  have E := DFunLike.congr_fun H (α.symm (Finsupp.single r 1))
  change realizeSplits I χ _ t (gl (α.symm (Finsupp.single r 1))) =
    realizeSplits I χ _ t (gr (α (α.symm (Finsupp.single r 1)))) at E
  rw [LinearEquiv.apply_symm_apply, show gr (Finsupp.single r 1) = _ from
    Finsupp.domLCongr_single (rightChannelTree I x y z t) r (1:k), realizeSplits_single, one_smul] at E
  rw [← E, ← leftChannelTree_project I χ]
  erw [realizeSplits_project I χ (τ := τ) (leftShape x y z) t _ (leftChannelTree I x y z t l)]
  simp [gl, α, Finsupp.domLCongr_apply]

end TYSemigroups.Diagram
