import TYSemigroups.CombSpanning
import TYSemigroups.DualTreeSpan
import TYSemigroups.GlobalTreeChange

/-!
# Left combs for the actual diagram presentation

The chosen bracketing of a word fuses its strands in order, starting at
the left. Its labels and projection/inclusion maps are those of the raw
vertex calculus, and its resolution follows from fixed-tree cancellation.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Field k] [Fintype A] {I : GroupIdeal A S}

namespace Word

/-- Starting with the first strand, attach one new leaf on the right. -/
def leftComb (U : Word S) : FreeMagma (Option S) :=
  U.tail.foldl (fun t x => .mul t (.of x)) (.of U.head)

omit [Semigroup S] in
private theorem fold_boundary (T : FreeMagma (Option S)) (xs : List (Option S)) :
    fusionWord (xs.foldl (fun t x => .mul t (.of x)) T) =
      ⟨(fusionWord T).head, (fusionWord T).tail ++ xs⟩ := by
  induction xs generalizing T with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, fusionWord, Word.one, Word.append, List.append_assoc,
      List.cons_append, List.nil_append]

omit [Semigroup S] in
@[simp] theorem leftComb_word (U : Word S) : fusionWord U.leftComb = U := by
  obtain ⟨x,xs⟩ := U
  exact fold_boundary (.of x) xs

end Word

private noncomputable instance rootFintype (T : FreeMagma (Option S)) (r : Option S) :
    Fintype (FusionProjection I T r) :=
  Fintype.ofInjective (fun p : FusionProjection I T r => (⟨r,p⟩ : FusionProjection.Labelled I T))
    (fun _ _ h => by cases h; rfl)

private noncomputable def projOn (R : Relations I k) {U : Word S} {T : FreeMagma (Option S)}
    (h : fusionWord T = U) {r : Option S} (a : FusionProjection I T r) : Hom R U (Word.one r) :=
  castQ h rfl (a.project R)

private noncomputable def inclOn (R : Relations I k) {U : Word S} {T : FreeMagma (Option S)}
    (h : fusionWord T = U) {r : Option S} (a : FusionProjection I T r) : Hom R (Word.one r) U :=
  castQ rfl h (a.includeTree R)

private theorem cancelOn (R : Relations I k) {U T} (h : fusionWord T = U)
    {r : Option S} (p : FusionProjection I T r) :
    compQ R (inclOn R h p) (projOn R h p) = ofRaw R (Raw.id (Word.one r)) := by
  subst U
  exact p.cancel R

private theorem orthogonalOn (R : Relations I k) {U T} (h : fusionWord T = U)
    {r s : Option S} (p : FusionProjection I T r) (q : FusionProjection I T s)
    (hne : (⟨r,p⟩ : FusionProjection.Labelled I T) ≠ ⟨s,q⟩) :
    compQ R (inclOn R h p) (projOn R h q) = 0 := by
  subst U
  exact p.orthogonal R q hne

private theorem completeOn (R : Relations I k) [Fintype S] {U T} (h : fusionWord T = U) :
    (∑ r, ∑ a : FusionProjection I T r, compQ R (projOn R h a) (inclOn R h a)) =
      ofRaw R (Raw.id U) := by
  subst U
  rw [← Fintype.sum_sigma']
  have hi : (Sigma.instFintype : Fintype (FusionProjection.Labelled I T)) =
      FusionProjection.labelledFintype T := Subsingleton.elim _ _
  rw [hi]
  exact FusionProjection.complete R T

/-- The fixed comb family in the actual presented Hom spaces. No evaluation
or faithfulness hypothesis is used for this construction. -/
noncomputable def fixedComb (R : Relations I k) [Fintype S] : CombFamily R where
  Index U r := FusionProjection I U.leftComb r
  finiteIndex U r := rootFintype U.leftComb r
  P := fun {U _} a => projOn R U.leftComb_word a
  J := fun {U _} a => inclOn R U.leftComb_word a
  cancel {U _} a := cancelOn R U.leftComb_word a
  off {U _} a b h := orthogonalOn R U.leftComb_word a b (fun e => h (by cases e; rfl))
  other {U _ _} a b h := orthogonalOn R U.leftComb_word a b (fun e => h (congrArg Sigma.fst e))
  complete U := completeOn R U.leftComb_word
  strand r := .leaf r
  strand_P _ := rfl
  strand_J _ := rfl
  fork r s t := .join (.leaf r) (.leaf s) t
  fork_P r s t := by
    change compQ R (tensorQ R (ofRaw R (Raw.id (.one r))) (ofRaw R (Raw.id (.one s))))
      (ofRaw R (Raw.proj r s t)) = _
    rw [tensorQ_ofRaw]
    have hid : ofRaw R ((Raw.id (.one r)).tensor (Raw.id (.one s))) =
        ofRaw R (Raw.id ((Word.one r).append (.one s))) := law_eq R (.tensor_id _ _)
    rw [hid, compQ_id_left]
  fork_J r s t := by
    change compQ R (ofRaw R (Raw.incl r s t))
      (tensorQ R (ofRaw R (Raw.id (.one r))) (ofRaw R (Raw.id (.one s)))) = _
    rw [tensorQ_ofRaw]
    have hid : ofRaw R ((Raw.id (.one r)).tensor (Raw.id (.one s))) =
        ofRaw R (Raw.id ((Word.one r).append (.one s))) := law_eq R (.tensor_id _ _)
    rw [hid, compQ_id_right]


/-- Rebracketing for projections only. There is no analogous hypothesis
on inclusions: it follows from resolving the target tree and cancelling. -/
def FusionRebracketing (R : Relations I k) : Prop :=
  ∀ {T T' : FreeMagma (Option S)} (h : fusionWord T = fusionWord T') {r : Option S}
    (p : FusionProjection I T r), castQ h rfl (p.project R) ∈
      Submodule.span k (Set.range (fun q : FusionProjection I T' r => q.project R))

private theorem castSpan {X Y : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (e : X ≃ₗ[k] Y) {ι : Type*} (f : ι → X)
    {x : X} (h : x ∈ Submodule.span k (Set.range f)) :
    e x ∈ Submodule.span k (Set.range (fun i => e (f i))) := by
  let Q := Submodule.span k (Set.range (fun i => e (f i)))
  have le : Submodule.span k (Set.range f) ≤ Q.comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact le h

private theorem graftP {R : Relations I k} {L M : FreeMagma (Option S)} {U V x y}
    (hU : fusionWord L = U) (hV : fusionWord M = V) (a : FusionProjection I L x)
    (b : FusionProjection I M y) (t : outputs I x y) :
    compQ R (tensorQ R (projOn R hU a) (projOn R hV b)) (ofRaw R (Raw.proj x y t)) =
      projOn R (T := .mul L M) (congrArg₂ Word.append hU hV) (a.join b t) := by
  subst U; subst V; rfl

private theorem graftJ {R : Relations I k} {L M : FreeMagma (Option S)} {U V x y}
    (hU : fusionWord L = U) (hV : fusionWord M = V) (a : FusionProjection I L x)
    (b : FusionProjection I M y) (t : outputs I x y) :
    compQ R (ofRaw R (Raw.incl x y t)) (tensorQ R (inclOn R hU a) (inclOn R hV b)) =
      inclOn R (T := .mul L M) (congrArg₂ Word.append hU hV) (a.join b t) := by
  subst U; subst V; rfl

private theorem transportedProjection {R : Relations I k} (rebracket : FusionRebracketing R)
    {T T' : FreeMagma (Option S)} {U : Word S} {r} (h : fusionWord T = U)
    (h' : fusionWord T' = U) (p : FusionProjection I T r) :
    projOn R h p ∈ Submodule.span k (Set.range (fun q : FusionProjection I T' r => projOn R h' q)) := by
  subst U
  have h₁ := rebracket h'.symm p
  have h₂ := castSpan (k := k) (castQ h' rfl)
    (fun q : FusionProjection I T' r => q.project R) h₁
  have inv {X Y : Word S} (h : X = Y) (f : Hom R Y (Word.one r)) :
      castQ h rfl (castQ h.symm rfl f) = f := by subst Y; rfl
  rw [inv] at h₂
  exact h₂

private theorem transportedInclusion {R : Relations I k} (rebracket : FusionRebracketing R)
    {T T' : FreeMagma (Option S)} {U : Word S} {r} (h : fusionWord T = U)
    (h' : fusionWord T' = U) (p : FusionProjection I T r) :
    inclOn R h p ∈ Submodule.span k (Set.range (fun q : FusionProjection I T' r => inclOn R h' q)) := by
  subst U
  have h₁ := FusionProjection.include_mem_of_project_mem R h'.symm (fun _ q => rebracket h' q) p
  have h₂ := castSpan (k := k) (castQ rfl h')
    (fun q : FusionProjection I T' r => q.includeTree R) h₁
  have inv {X Y : Word S} (h : X = Y) (f : Hom R (Word.one r) Y) :
      castQ rfl h (castQ rfl h.symm f) = f := by subst Y; rfl
  rw [inv] at h₂
  exact h₂

/-- The two graft changes for the concrete combs follow from the projection
change of tree alone, including the casts which identify the boundary words. -/
theorem fixedComb_graftChanges (R : Relations I k) [Fintype S] (h : FusionRebracketing R) :
    (fixedComb R).GraftChanges := by
  constructor
  · intro U V r s a b t
    change compQ R (tensorQ R (projOn R U.leftComb_word a) (projOn R V.leftComb_word b))
        (ofRaw R (Raw.proj r s t)) ∈ _
    rw [graftP]
    exact transportedProjection h _ (U.append V).leftComb_word _
  · intro U V r s a b t
    change compQ R (ofRaw R (Raw.incl r s t))
        (tensorQ R (inclOn R U.leftComb_word a) (inclOn R V.leftComb_word b)) ∈ _
    rw [graftJ]
    exact transportedInclusion h _ (U.append V).leftComb_word _

/-- Proposition 5D.1 reduced to changing bracketings of fusion maps.
The resulting span is the one in the actual diagram quotient. -/
theorem fixedComb_spans_of_rebracketing (R : Relations I k) [Fintype S]
    (h : FusionRebracketing R) (U V : Word S) : (fixedComb R).pairSpan U V = ⊤ :=
  (fixedComb R).span_eq_top (fixedComb_graftChanges R h) U V

section Global

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A] [Fintype S]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

/-- Proposition 5D.1 for arbitrary nonempty boundary words in the presented
category, with the normalization on τ and no change-of-tree input. -/
theorem fixedComb_spans (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (U V : Word S) :
    (fixedComb (globalRelations I χ τ)).pairSpan U V = ⊤ :=
  fixedComb_spans_of_rebracketing _ (fun {_ _} h {_} p => FusionProjection.project_mem_of_sameWord I χ hτ h p) U V

end Global
end TYSemigroups.Diagram
