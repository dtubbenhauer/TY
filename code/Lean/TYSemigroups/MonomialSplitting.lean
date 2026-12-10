import TYSemigroups.QuotientTreeResolution

/-!
# Splitting a monomial change of bracketing

For the rows of the fusion table with one channel in each output block,
a matching of the actual fusion projections gives the reverse scalar
on the corresponding splitting trees. The proof uses fixed-tree
orthogonality and completeness in the quotient.
-/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private theorem cast_comp {U V W W' : Word S} (h : W = W')
    (f : Hom R U W) (g : Hom R W V) :
    compQ R (h ▸ f : Hom R U W') (h ▸ g : Hom R W' V) = compQ R f g := by
  cases h
  rfl

/-- For a root-preserving matching, equality of all reindexed projections
up to scalar determines the corresponding reverse splitting identity.
The multipliers may depend on the root and the whole tree labelling. -/
theorem splitting_of_monomial {L T : FreeMagma (Option S)} (hw : fusionWord L = fusionWord T)
    (matchTree : ∀ {x}, FusionProjection I T x → FusionProjection I L x)
    (hinj : Function.Injective (fun p : Labelled I T => (⟨p.1, matchTree p.2⟩ : Labelled I L)))
    (c : Labelled I T → k)
    (row : ∀ (p : Labelled I T), p.2.project R =
      c p • (hw ▸ (matchTree p.2).project R : Hom R (fusionWord T) (Word.one p.1)))
    (p : Labelled I T) :
    (hw ▸ (matchTree p.2).includeTree R : Hom R (Word.one p.1) (fusionWord T)) =
      c p • p.2.includeTree R := by
  classical
  let transport {V : Word S} (f : Hom R (fusionWord L) V) : Hom R (fusionWord T) V :=
    hw ▸ f
  let transposeBoundary {U : Word S} (f : Hom R U (fusionWord L)) : Hom R U (fusionWord T) :=
    hw ▸ f
  have between {U V : Word S} (f : Hom R U (fusionWord L)) (g : Hom R (fusionWord L) V) :
      compQ R (transposeBoundary f) (transport g) = compQ R f g :=
    cast_comp R hw f g
  let f := transposeBoundary ((matchTree p.2).includeTree R)
  change f = _
  calc
    f = compQ R f (ofRaw R (Raw.id (fusionWord T))) := (compQ_id_right R _).symm
    _ = ∑ q : Labelled I T, compQ R (compQ R f (q.2.project R)) (q.2.includeTree R) := by
      rw [← complete R T, map_sum]
      simp only [compQ_assoc]
    _ = _ := by
      rw [Finset.sum_eq_single p]
      · rw [row p, map_smul]
        change compQ R (c p • compQ R (transposeBoundary _) (transport _)) _ = _
        rw [between, cancel, map_smul, LinearMap.smul_apply, compQ_id_left]
      · intro q _ hqp
        rw [row q, map_smul]
        change compQ R (c q • compQ R (transposeBoundary _) (transport _)) _ = 0
        rw [between, orthogonal R _ _ (fun h => hqp (hinj h.symm))]
        simp
      · simp

end TYSemigroups.Diagram.FusionProjection
