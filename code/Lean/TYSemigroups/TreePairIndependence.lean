import TYSemigroups.QuotientTreeResolution
import TYSemigroups.PathEvaluation
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Coefficients of tree pairs can be isolated inside the quotient by
closing the source with the chosen inclusion and the target with its
projection. This detects each coefficient as soon as the identity of that
root survives. No spanning assertion is used. -/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)
variable {U V : FreeMagma (Option S)}

/-- A labelled source and target tree with their common root. -/
abbrev Pairs (I : GroupIdeal A S) (U V : FreeMagma (Option S)) :=
  Σ a, FusionProjection I U a × FusionProjection I V a

/-- The projection for the source followed by the inclusion for the target. -/
noncomputable def pairMap (p : Pairs I U V) : Hom R (fusionWord U) (fusionWord V) :=
  compQ R (p.2.1.project R) (p.2.2.includeTree R)

/-- Close both ends of a morphism using the selected labellings of the trees. -/
noncomputable def coefficientMap (p : Pairs I U V) :
    Hom R (fusionWord U) (fusionWord V) →ₗ[k] Hom R (.one p.1) (.one p.1) :=
  ((LinearMap.flip (compQ R)) (p.2.2.project R)).comp (compQ R (p.2.1.includeTree R))

open scoped Classical in
theorem coefficient_pairMap (p q : Pairs I U V) :
    coefficientMap R p (pairMap R q) =
      if q = p then ofRaw R (Raw.id (.one p.1)) else 0 := by
  classical
  obtain ⟨a,p,p'⟩ := p
  obtain ⟨b,q,q'⟩ := q
  change compQ R (compQ R (p.includeTree R) (compQ R (q.project R) (q'.includeTree R)))
    (p'.project R) = _
  rw [← compQ_assoc R (p.includeTree R), compQ_assoc]
  by_cases hs : (⟨a,p⟩ : Labelled I U) = ⟨b,q⟩
  · cases hs
    rw [p.cancel, compQ_id_left]
    by_cases ht : q' = p'
    · subst q'
      simp [cancel]
    · rw [orthogonal R q' p' (fun h => ht (by simpa using h))]
      simp [ht]
  · rw [orthogonal R p q hs]
    have hne : (⟨b,q,q'⟩ : Pairs I U V) ≠ ⟨a,p,p'⟩ := by
      intro h
      apply hs
      exact (congrArg (fun z : Pairs I U V => (⟨z.1,z.2.1⟩ : Labelled I U)) h).symm
    simp [hne]

/-- The actual tree-pair elements of the quotient are linearly independent
whenever each simple identity survives. -/
theorem pairMap_linearIndependent
    (hroot : ∀ a : Option S, ofRaw R (Raw.id (Word.one a)) ≠ 0) :
    LinearIndependent k (pairMap R : Pairs I U V → Hom R (fusionWord U) (fusionWord V)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hsum p hp
  have hx := congrArg (coefficientMap R p) hsum
  have isolated : c p • ofRaw R (Raw.id (Word.one p.1)) = 0 := by
    simpa [map_sum, coefficient_pairMap, smul_ite, hp] using hx
  exact (smul_eq_zero.mp isolated).resolve_right (hroot _)

section Global

variable {B : Type*} [CommGroup B] [Fintype B]

/-- Independence in Theorem 5D.3 for any two fixed bracketings in the actual
global TY presentation. This uses the regular path evaluation only to show
that each individual root identity is nonzero. -/
theorem globalPairMap_linearIndependent (I : GroupIdeal B S)
    (χ : TYBicharacter B k) (τ : k) (hτ : (Fintype.card B : k) * τ ^ 2 = 1)
    (U V : FreeMagma (Option S)) :
    LinearIndependent k (pairMap (globalRelations I χ τ) :
      Pairs I U V → GlobalHom I χ τ (fusionWord U) (fusionWord V)) :=
  pairMap_linearIndependent _ (strand_identity_ne_zero I χ τ hτ)

end Global

end TYSemigroups.Diagram.FusionProjection
