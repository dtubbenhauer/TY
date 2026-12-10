import TYSemigroups.DiagramCategory
import TYSemigroups.GlobalRecoupling

/-!
# Three-red trees in the diagram quotient

The fusion and splitting trees below use precisely the trivalent generators
of Definition 5B.6. Their cancellation and completeness already follow from
the vertex relations, independently of the chosen recoupling coefficients.
-/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

abbrev red : Word S := Word.one none
abbrev pair : Word S := (red (S := S)).append red
abbrev triple : Word S := (red (S := S)).append pair

private abbrev ltriple : Word S := (pair (S := S)).append red

noncomputable section

private abbrev rr (a : A) : outputs I none none :=
  ⟨some (I.incl a), by classical simp [outputs, FusionRules.simple]⟩

private abbrev br (a : A) : outputs I (some (I.incl a)) none :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

private abbrev rb (a : A) : outputs I none (some (I.incl a)) :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

private abbrev p (x y : Option S) (t : outputs I x y) := ofRaw R (Raw.proj x y t)
private abbrev i (x y : Option S) (t : outputs I x y) := ofRaw R (Raw.incl x y t)
private abbrev ident (U : Word S) := ofRaw R (Raw.id U)

/-- The actual left fusion tree, in the conventions of (5B.5). -/
def PL (a : A) : Hom R triple red :=
  ofRaw R (leftFusion I none none none (some (I.incl a)) none)

def PR (a : A) : Hom R triple red :=
  ofRaw R (rightFusion I none none none (some (I.incl a)) none)

def IL (a : A) : Hom R red triple :=
  compQ R (i R _ _ (br a)) (tensorQ R (i R _ _ (rr a)) (ident R red))

def IR (a : A) : Hom R red triple :=
  compQ R (i R _ _ (rb a)) (tensorQ R (ident R red) (i R _ _ (rr a)))

private theorem PL_eq (a : A) :
    PL R a = compQ R (tensorQ R (p R _ _ (rr a)) (ident R red)) (p R _ _ (br a)) := by
  simp only [PL, leftFusion, p, ident, tensorQ_ofRaw, compQ_ofRaw]

private theorem PR_eq (a : A) :
    PR R a = compQ R (tensorQ R (ident R red) (p R _ _ (rr a))) (p R _ _ (rb a)) := by
  simp only [PR, rightFusion, p, ident, tensorQ_ofRaw, compQ_ofRaw]

private theorem tensor_id_id (U V : Word S) :
    tensorQ R (ident R U) (ident R V) = ident R (U.append V) := by
  rw [tensorQ_ofRaw]
  exact law_eq R (.tensor_id U V)

private theorem whiskerR_comp {U V W : Word S} (f : Raw I U V) (g : Raw I V W) :
    compQ R (tensorQ R (ofRaw R f) (ident R red)) (tensorQ R (ofRaw R g) (ident R red)) =
      tensorQ R (compQ R (ofRaw R f) (ofRaw R g)) (ident R red) := by
  have hi : compQ R (ident R red) (ident R red) = ident R red := compQ_id_left R _
  conv_rhs => rw [← hi]
  simp only [ident, tensorQ_ofRaw, compQ_ofRaw]
  exact (law_eq R (.interchange f g (Raw.id red) (Raw.id red))).symm

private theorem whiskerL_comp {U V W : Word S} (f : Raw I U V) (g : Raw I V W) :
    compQ R (tensorQ R (ident R red) (ofRaw R f)) (tensorQ R (ident R red) (ofRaw R g)) =
      tensorQ R (ident R red) (compQ R (ofRaw R f) (ofRaw R g)) := by
  have hi : compQ R (ident R red) (ident R red) = ident R red := compQ_id_left R _
  conv_rhs => rw [← hi]
  simp only [ident, tensorQ_ofRaw, compQ_ofRaw]
  exact (law_eq R (.interchange (Raw.id red) (Raw.id red) f g)).symm

private theorem rr_ne {a b : A} (h : a ≠ b) : rr (I := I) a ≠ rr b :=
  fun h' => h (I.incl_injective (Option.some.inj (congrArg Subtype.val h')))

theorem cancelL [DecidableEq A] (a c : A) :
    compQ R (IL R a) (PL R c) = if a = c then ident R red else 0 := by
  change compQ R (V := ltriple) (IL R a) (PL R c) = _
  rw [IL, PL_eq]
  erw [compQ_assoc R (i R _ _ (br a)) (tensorQ R (i R _ _ (rr a)) (ident R red)) _]
  erw [← compQ_assoc R (tensorQ R (i R _ _ (rr a)) (ident R red))
    (tensorQ R (p R _ _ (rr c)) (ident R red)) (p R _ _ (br c))]
  rw [whiskerR_comp R (Raw.incl none none (rr a)) (Raw.proj none none (rr c))]
  by_cases h : a = c
  · subst c
    rw [if_pos rfl, vertex_cancel R _ _ (rr a), tensor_id_id, compQ_id_left, vertex_cancel R _ _ (br a)]
  · rw [if_neg h, vertex_orthogonal R _ _ _ _ (rr_ne h)]
    simp

theorem cancelR [DecidableEq A] (a c : A) :
    compQ R (IR R a) (PR R c) = if a = c then ident R red else 0 := by
  rw [IR, PR_eq]
  rw [compQ_assoc R (i R _ _ (rb a)) (tensorQ R (ident R red) (i R _ _ (rr a))) _]
  rw [← compQ_assoc R (tensorQ R (ident R red) (i R _ _ (rr a))) (tensorQ R (ident R red) (p R _ _ (rr c))) (p R _ _ (rb c)), whiskerL_comp]
  by_cases h : a = c
  · subst c
    rw [if_pos rfl, vertex_cancel R _ _ (rr a), tensor_id_id, compQ_id_left, vertex_cancel R _ _ (rb a)]
  · rw [if_neg h, vertex_orthogonal R _ _ _ _ (rr_ne h)]
    simp

/-- The binary channel idempotent on two red strands. -/
def binaryProjector (a : A) : Hom R pair pair := compQ R (p R _ _ (rr a)) (i R _ _ (rr a))

private theorem unique_complete {x y : Option S} (u : outputs I x y)
    (hu : ∀ t : outputs I x y, t = u) :
    compQ R (p R x y u) (i R x y u) = ident R ((Word.one x).append (Word.one y)) := by
  classical
  unfold ident
  rw [← vertex_complete R x y, Finset.sum_eq_single u]
  · intro t _ h
    exact (h (hu t)).elim
  · simp

theorem left_pair_projector (a : A) :
    compQ R (PL R a) (IL R a) = tensorQ R (binaryProjector R a) (ident R red) := by
  change compQ R (U := ltriple) (W := ltriple) (PL R a) (IL R a) = _
  rw [PL_eq, IL]
  rw [compQ_assoc R (tensorQ R (p R _ _ (rr a)) (ident R red)) (p R _ _ (br a)) _]
  erw [← compQ_assoc R (p R _ _ (br a)) (i R _ _ (br a)) (tensorQ R (i R _ _ (rr a)) (ident R red))]
  unfold binaryProjector
  rw [unique_complete R (br a), compQ_id_left, whiskerR_comp]
  rintro ⟨t, ht⟩
  apply Subtype.ext
  simpa [br, outputs, FusionRules.simple] using ht

theorem right_pair_projector (a : A) :
    compQ R (PR R a) (IR R a) = tensorQ R (ident R red) (binaryProjector R a) := by
  rw [PR_eq, IR]
  rw [compQ_assoc R (tensorQ R (ident R red) (p R _ _ (rr a))) (p R _ _ (rb a)) _]
  rw [← compQ_assoc R (p R _ _ (rb a)) (i R _ _ (rb a)) (tensorQ R (ident R red) (i R _ _ (rr a)))]
  unfold binaryProjector
  rw [unique_complete R (rb a), compQ_id_left, whiskerL_comp]
  rintro ⟨t, ht⟩
  apply Subtype.ext
  simpa [rb, outputs, FusionRules.simple] using ht

/-- Enumerating admissible `mm` output labels is equivalent to enumerating `A`. -/
noncomputable def redChannels : A ≃ outputs I none none := by
  classical
  apply Equiv.ofBijective rr
  constructor
  · exact fun a b h => I.incl_injective (Option.some.inj (congrArg Subtype.val h))
  · rintro ⟨t, ht⟩
    simp [outputs, FusionRules.simple] at ht
    obtain ⟨a, rfl⟩ := ht
    exact ⟨a, rfl⟩

theorem binary_complete : ∑ a, binaryProjector R a = ident R pair := by
  calc
    _ = ∑ t : outputs I none none, compQ R (p R _ _ t) (i R _ _ t) :=
      (redChannels (I := I)).sum_comp (fun t => compQ R (p R _ _ t) (i R _ _ t))
    _ = _ := vertex_complete R none none

theorem completeL : ∑ a, compQ R (PL R a) (IL R a) = ident R triple := by
  simp_rw [left_pair_projector]
  have h := congrArg (fun z => tensorQ R z (ident R red)) (binary_complete R)
  simpa only [map_sum, LinearMap.sum_apply, tensor_id_id] using h

theorem completeR : ∑ a, compQ R (PR R a) (IR R a) = ident R triple := by
  simp_rw [right_pair_projector]
  rw [← map_sum, binary_complete, tensor_id_id]

end
end TYSemigroups.Diagram.ThreeRedTrees
