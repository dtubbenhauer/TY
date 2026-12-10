import TYSemigroups.QuotientTreeResolution

/-! A change of spanning fusion projections changes splitting inclusions in
the opposite direction. Resolving the identity with the second tree reduces
the claim to cancellation against the first tree. -/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private theorem transport_pair {U V X Y : Word S} (h : U = V) (f : Hom R X U) (g : Hom R V Y) :
    compQ R (castQ rfl h f) g = compQ R f (castQ h.symm rfl g) := by cases h; rfl

/-- From fixed-root projection expansions for `T'` in `T`, obtain splitting
expansions for `T` in `T'`. Neither a dimension count nor independence of
generating diagrams is required. -/
theorem include_mem_of_project_mem {T T' : FreeMagma (Option S)} (h : fusionWord T = fusionWord T')
    (hP : ∀ (r : Option S) (q : FusionProjection I T' r),
      castQ h.symm rfl (q.project R) ∈
        Submodule.span k (Set.range (fun p : FusionProjection I T r => p.project R)))
    {a : Option S} (p : FusionProjection I T a) :
    castQ rfl h (p.includeTree R) ∈
      Submodule.span k (Set.range (fun q : FusionProjection I T' a => q.includeTree R)) := by
  classical
  let V := Submodule.span k (Set.range (fun q : FusionProjection I T' a => q.includeTree R))
  let j := castQ rfl h (p.includeTree R)
  change j ∈ V
  have expand : j = ∑ z : Labelled I T', compQ R j (compQ R (z.2.project R) (z.2.includeTree R)) := by
    rw [← map_sum, complete, compQ_id_right]
  rw [expand]
  apply Submodule.sum_mem
  rintro ⟨r,q⟩ _
  change compQ R j (compQ R (q.project R) (q.includeTree R)) ∈ V
  rw [← compQ_assoc]
  change compQ R (compQ R (castQ rfl h (p.includeTree R)) (q.project R)) (q.includeTree R) ∈ V
  rw [transport_pair]
  let F := ((compQ R).flip (q.includeTree R)).comp (compQ R (p.includeTree R))
  change F (castQ h.symm rfl (q.project R)) ∈ V
  have bound : Submodule.span k (Set.range (fun s : FusionProjection I T r => s.project R)) ≤
      V.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change compQ R (compQ R (p.includeTree R) (s.project R)) (q.includeTree R) ∈ V
    by_cases hs : (⟨a,p⟩ : Labelled I T) = ⟨r,s⟩
    · cases hs
      rw [p.cancel, compQ_id_left]
      exact Submodule.subset_span ⟨q,rfl⟩
    · simp only [orthogonal R p s hs, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
  exact bound (hP r q)

end TYSemigroups.Diagram.FusionProjection
