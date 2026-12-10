import TYSemigroups.DiagramTensor

/-!
# Spanning by tree pairs in the diagram quotient

We isolate the two graft changes needed in Proposition 5D.1. The tensor
and composition steps below take place in the quotient of raw diagrams.
Orthogonality, completeness and the strand and single-vertex cases are
specified on the chosen family. No source-spanning condition on a Hom
space is an input.
-/

namespace TYSemigroups.Diagram

universe u v w i
variable {A : Type v} {S : Type u} {k : Type w} [Group A] [Semigroup S] [Field k]
    [Fintype A] {I : GroupIdeal A S} {R : Relations I k}

/-- Fixed-root combs with their cancellation, resolution and elementary trees. -/
structure CombFamily (R : Relations I k) [Fintype S] where
  Index : Word S → Option S → Type i
  [finiteIndex : ∀ U r, Fintype (Index U r)]
  P {U r} : Index U r → Hom R U (Word.one r)
  J {U r} : Index U r → Hom R (Word.one r) U
  cancel {U r} (a : Index U r) : compQ R (J a) (P a) = ofRaw R (Raw.id (Word.one r))
  off {U r} (a b : Index U r) (hne : a ≠ b) : compQ R (J a) (P b) = 0
  other {U r s} (a : Index U r) (b : Index U s) (hne : r ≠ s) : compQ R (J a) (P b) = 0
  complete (U : Word S) : (∑ r, ∑ a : Index U r, compQ R (P a) (J a)) = ofRaw R (Raw.id U)
  strand (r : Option S) : Index (Word.one r) r
  strand_P (r : Option S) : P (strand r) = ofRaw R (Raw.id (Word.one r))
  strand_J (r : Option S) : J (strand r) = ofRaw R (Raw.id (Word.one r))
  fork (r s : Option S) (t : outputs I r s) : Index ((Word.one r).append (Word.one s)) t.val
  fork_P (r s : Option S) (t : outputs I r s) : P (fork r s t) = ofRaw R (Raw.proj r s t)
  fork_J (r s : Option S) (t : outputs I r s) : J (fork r s t) = ofRaw R (Raw.incl r s t)

namespace CombFamily

variable [Fintype S] (C : CombFamily R)

attribute [instance] finiteIndex

/-- The elementary pairs with the same root on both halves. -/
def pairs (U V : Word S) : Set (Hom R U V) :=
  {e | ∃ (r : Option S) (a : C.Index U r) (b : C.Index V r), e = compQ R (C.P a) (C.J b)}

abbrev pairSpan (U V : Word S) := Submodule.span k (C.pairs U V)

theorem pair_mem {U V r} (a : C.Index U r) (b : C.Index V r) :
    compQ R (C.P a) (C.J b) ∈ C.pairSpan U V :=
  Submodule.subset_span ⟨r, a, b, rfl⟩

/-- The change of tree needed below is only for a graft of two chosen combs
with one specified final vertex. The expansion preserves the output root. -/
structure GraftChanges : Prop where
  fuse {U V r s} (a : C.Index U r) (b : C.Index V s) (t : outputs I r s) :
    compQ R (tensorQ R (C.P a) (C.P b)) (ofRaw R (Raw.proj r s t)) ∈
      Submodule.span k (Set.range (C.P (U := U.append V) (r := t.val)))
  split {U V r s} (a : C.Index U r) (b : C.Index V s) (t : outputs I r s) :
    compQ R (ofRaw R (Raw.incl r s t)) (tensorQ R (C.J a) (C.J b)) ∈
      Submodule.span k (Set.range (C.J (U := U.append V) (r := t.val)))

private theorem bilinear_mem {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module k X] [Module k Y] [Module k Z]
    (B : X →ₗ[k] Y →ₗ[k] Z) {s : Set X} {t : Set Y} {P : Submodule k Z}
    (onGens : ∀ x ∈ s, ∀ y ∈ t, B x y ∈ P)
    {x y} (hx : x ∈ Submodule.span k s) (hy : y ∈ Submodule.span k t) : B x y ∈ P := by
  have h₁ : Submodule.span k s ≤ P.comap (B.flip y) := by
    apply Submodule.span_le.mpr
    intro a ha
    change B a y ∈ P
    have h₂ : Submodule.span k t ≤ P.comap (B a) := Submodule.span_le.mpr (onGens a ha)
    exact h₂ hy
  exact h₁ hx

theorem comp_mem {U V W : Word S} {f : Hom R U V} {g : Hom R V W}
    (hf : f ∈ C.pairSpan U V) (hg : g ∈ C.pairSpan V W) :
    compQ R f g ∈ C.pairSpan U W := by
  apply bilinear_mem (compQ R) _ hf hg
  rintro _ ⟨r, a, b, rfl⟩ _ ⟨s, c, d, rfl⟩
  rw [compQ_assoc, ← compQ_assoc R (C.J b) (C.P c)]
  by_cases hrs : r = s
  · subst s
    by_cases hbc : b = c
    · subst c
      simpa only [C.cancel, compQ_id_left] using C.pair_mem a d
    · simp [C.off b c hbc]
  · simp [C.other b c hrs]

private theorem combine {U V r} {f : Hom R U (Word.one r)} {g : Hom R (Word.one r) V}
    (hf : f ∈ Submodule.span k (Set.range (C.P (U := U) (r := r))))
    (hg : g ∈ Submodule.span k (Set.range (C.J (U := V) (r := r)))) :
    compQ R f g ∈ C.pairSpan U V := by
  apply bilinear_mem (compQ R) _ hf hg
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact C.pair_mem a b

theorem tensor_mem (moves : C.GraftChanges) {U V W X : Word S}
    {f : Hom R U V} {g : Hom R W X} (hf : f ∈ C.pairSpan U V) (hg : g ∈ C.pairSpan W X) :
    tensorQ R f g ∈ C.pairSpan (U.append W) (V.append X) := by
  apply bilinear_mem (tensorQ R) _ hf hg
  rintro _ ⟨r, a, a', rfl⟩ _ ⟨s, b, b', rfl⟩
  rw [tensorQ_interchange]
  let p := tensorQ R (C.P a) (C.P b)
  let j := tensorQ R (C.J a') (C.J b')
  change compQ R p j ∈ _
  have expand : compQ R p j =
      ∑ t : outputs I r s, compQ R (compQ R p (ofRaw R (Raw.proj r s t)))
        (compQ R (ofRaw R (Raw.incl r s t)) j) := by
    calc
      _ = compQ R p (compQ R (ofRaw R (Raw.id _)) j) := by rw [compQ_id_left]
      _ = _ := by
        rw [← vertex_complete R r s, map_sum, LinearMap.sum_apply, map_sum]
        simp only [compQ_assoc]
  rw [expand]
  apply Submodule.sum_mem
  intro t _
  exact C.combine (moves.fuse a b t) (moves.split a' b' t)

/-- Proposition 5D.1 under the two fixed-root change-of-comb assertions.
The inner induction is on the actual diagram constructors. The outer
induction extends this to all classes in the linear quotient. -/
theorem span_eq_top (moves : C.GraftChanges) (U V : Word S) : C.pairSpan U V = ⊤ := by
  have raw {U V : Word S} (f : Raw I U V) : ofRaw R f ∈ C.pairSpan U V := by
    induction f with
    | id U =>
      rw [← C.complete]
      exact Submodule.sum_mem _ (fun r _ => Submodule.sum_mem _ (fun a _ => C.pair_mem a a))
    | proj r s t =>
      have h := C.pair_mem (C.fork r s t) (C.strand t.val)
      simpa only [C.fork_P, C.strand_J, compQ_id_right] using h
    | incl r s t =>
      have h := C.pair_mem (C.strand t.val) (C.fork r s t)
      simpa only [C.strand_P, C.fork_J, compQ_id_left] using h
    | comp f g hf hg =>
      rw [← compQ_ofRaw]
      exact C.comp_mem hf hg
    | tensor f g hf hg =>
      rw [← tensorQ_ofRaw]
      exact C.tensor_mem moves hf hg
  apply top_unique
  intro x hxTop
  clear hxTop
  induction x using hom_induction R with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single f c => exact Submodule.smul_mem _ c (raw f)

end CombFamily
end TYSemigroups.Diagram
