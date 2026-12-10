import TYSemigroups.TreeChange
import TYSemigroups.RotationChannels

/-! # Fixed-root projection spans from the elementary fusion rows -/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private theorem extend_span {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {J : Type*} (f : J → M) (map : M →ₗ[k] N) (P : Submodule k N) (h : ∀ j, map (f j) ∈ P)
    {u : M} (hu : u ∈ Submodule.span k (Set.range f)) : map u ∈ P := by
  have hle : Submodule.span k (Set.range f) ≤ P.comap map := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  exact hle hu

private theorem castQ_inv {U V X : Word S} (h : U = V) (f : Hom R U X) :
    castQ h.symm rfl (castQ h rfl f) = f := by cases h; rfl

/-- The root case of a genuine subtree rotation: the ordered input words and
their already chosen subtree labellings are retained in every term. -/
theorem graft_spans
    (bare : ∀ x y z t, Submodule.span k (Set.range (leftRow R x y z t)) =
      Submodule.span k (Set.range (rightRow R x y z t))) (U V W : FreeMagma (Option S)) :
    SpansTo R ((U * V) * W) (U * (V * W)) ∧ SpansTo R (U * (V * W)) ((U * V) * W) := by
  let h := Word.append_assoc (fusionWord U) (fusionWord V) (fusionWord W)
  constructor
  · refine ⟨h, fun {a} d => ?_⟩
    cases d with
    | @join _ _ e z pq r t =>
      cases pq with
      | @join _ _ x y p q j =>
        let F := compQ R (W := Word.one t.val) (graftThree (p.project R) (q.project R) (r.project R))
        let chosen : LeftChannel I x y z t.val := ⟨j, t.property⟩
        have hm : leftRow R x y z t.val chosen ∈ Submodule.span k (Set.range (rightRow R x y z t.val)) := by
          rw [← bare]
          exact Submodule.subset_span ⟨chosen, rfl⟩
        have images (b : RightChannel I x y z t.val) :
            F (rightRow R x y z t.val b) ∈ projectionSpan R (U * (V * W)) t.val := by
          have eq := project_right_graft R p q r b.val ⟨t.val,b.property⟩
          exact eq ▸ project_mem_span R (p.join (q.join r b.val) ⟨t.val,b.property⟩)
        have mem := extend_span _ F _ images hm
        exact (project_left_graft R p q r j t).symm ▸ mem
  · refine ⟨h.symm, fun {a} d => ?_⟩
    cases d with
    | @join _ _ x f p qr t =>
      cases qr with
      | @join _ _ y z q r j =>
        let F := (castQ (R := R) h.symm (rfl : Word.one t.val = Word.one t.val)).toLinearMap.comp
          (compQ R (graftThree (p.project R) (q.project R) (r.project R)))
        let chosen : RightChannel I x y z t.val := ⟨j,t.property⟩
        have hm : rightRow R x y z t.val chosen ∈ Submodule.span k (Set.range (leftRow R x y z t.val)) := by
          rw [bare]
          exact Submodule.subset_span ⟨chosen,rfl⟩
        have images (b : LeftChannel I x y z t.val) :
            F (leftRow R x y z t.val b) ∈ projectionSpan R ((U * V) * W) t.val := by
          have eq := project_left_graft R p q r b.val ⟨t.val,b.property⟩
          change castQ h.symm rfl (compQ R _ (ofRaw R _)) ∈ _
          rw [← eq, castQ_inv]
          exact project_mem_span R ((p.join q b.val).join r ⟨t.val,b.property⟩)
        have mem := extend_span _ F _ images hm
        apply (congrArg (castQ (R := R) h.symm (rfl : Word.one t.val = Word.one t.val))
          (project_right_graft R p q r j t)).symm ▸ mem

/-- Given the bare recoupling rows, any two bracketings of the same word have
the same fixed-root projection span. -/
theorem project_mem_of_bare
    (bare : ∀ x y z t, Submodule.span k (Set.range (leftRow R x y z t)) =
      Submodule.span k (Set.range (rightRow R x y z t))) {T T' : FreeMagma (Option S)}
    (h : fusionWord T = fusionWord T') {a : Option S} (p : FusionProjection I T a) :
    castQ h rfl (p.project R) ∈ projectionSpan R T' a := by
  obtain ⟨_, hp⟩ := spansTo_of_rootRotations R (graft_spans R bare) h
  exact hp p

end TYSemigroups.Diagram.FusionProjection
