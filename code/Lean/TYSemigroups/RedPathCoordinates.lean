import TYSemigroups.MixedCombChannels

/-! Prefix coordinates on the fixed splitting comb in §6B. A coordinate at
position `j : Fin r` is the root after `2*(j+1)` strands. -/

namespace TYSemigroups.Diagram.RedPath

open FusionTree
universe u v
variable {S : Type v}

abbrev oddWord (r : ℕ) : Word S := Word.redPower (2*r+1) (by omega)
abbrev evenWord (r : ℕ) : Word S := Word.redPower (2*r+2) (by omega)

/-- The recursive bracketing permits literal grafting of the newest two leaves. -/
def oddShape : ℕ → FreeMagma (Option S)
  | 0 => .of none
  | r+1 => .mul (.mul (oddShape r) (.of none)) (.of none)

def evenShape (r : ℕ) : FreeMagma (Option S) := .mul (oddShape r) (.of none)

private theorem replicate_snoc (n : ℕ) (a : α) :
    List.replicate (n+1) a = List.replicate n a ++ [a] :=
  List.replicate_add n 1 a

private theorem comb_snoc (h : Option S) (xs : List (Option S)) (x : Option S) :
    (Word.mk h (xs ++ [x])).leftComb = .mul (Word.mk h xs).leftComb (.of x) := by
  simp [Word.leftComb, List.foldl_append]

theorem oddShape_comb (r : ℕ) : (oddWord (S := S) r).leftComb = oddShape r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (Word.mk none (List.replicate (2*(r+1)) none)).leftComb = _
    rw [show 2*(r+1) = (2*r+1)+1 by omega, replicate_snoc (2*r+1), replicate_snoc (2*r),
      comb_snoc, comb_snoc]
    exact congrArg (fun t => FreeMagma.mul (.mul t (.of none)) (.of none)) ih

theorem evenShape_comb (r : ℕ) : (evenWord (S := S) r).leftComb = evenShape r := by
  change (Word.mk none (List.replicate (2*r+1) none)).leftComb = _
  rw [replicate_snoc, comb_snoc]
  exact congrArg (fun t => FreeMagma.mul t (.of none)) (oddShape_comb r)

@[simp] theorem oddShape_word (r : ℕ) : fusionWord (oddShape (S := S) r) = oddWord r := by
  rw [← oddShape_comb, Word.leftComb_word]

@[simp] theorem evenShape_word (r : ℕ) : fusionWord (evenShape (S := S) r) = evenWord r := by
  rw [← evenShape_comb, Word.leftComb_word]

variable {A : Type u} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

/-- The newest intermediate black root has label `a`. -/
noncomputable def rr (a : A) : outputs I none none :=
  ⟨some (I.incl a), by classical simp [outputs,FusionRules.simple]⟩

noncomputable def br (a : A) : outputs I (some (I.incl a)) none :=
  ⟨none, by classical simp [outputs,FusionRules.simple]⟩

/-- A splitting-comb index in paper order, starting with the root at two leaves. -/
noncomputable def oddTree : (r : ℕ) → (Fin r → A) → FusionProjection I (oddShape r) none
  | 0, _ => .leaf none
  | r+1, a =>
    ((oddTree r (Fin.init a)).join (.leaf none) (rr I (a (Fin.last r)))).join
      (.leaf none) (br I (a (Fin.last r)))

/-- For an even word the final black root is fixed separately. -/
noncomputable def evenTree (r : ℕ) (t : A) (a : Fin r → A) :
    FusionProjection I (evenShape r) (some (I.incl t)) :=
  (oddTree I r a).join (.leaf none) (rr I t)

/-- Extend an odd path by the new even root and its following red leaf. -/
noncomputable def extendOdd (r : ℕ) (x : A) (p : FusionProjection I (oddShape r) none) :
    FusionProjection I (oddShape (r+1)) none :=
  (p.join (.leaf none) (rr I x)).join (.leaf none) (br I x)

@[simp] theorem oddTree_snoc (r : ℕ) (a : Fin r → A) (x : A) :
    oddTree I (r+1) (Fin.snoc a x) = extendOdd I r x (oddTree I r a) := by
  change extendOdd I r ((Fin.snoc (α := fun _ : Fin (r+1) => A) a x) (Fin.last r)) (oddTree I r (Fin.init (Fin.snoc (α := fun _ : Fin (r+1) => A) a x))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

/-- Read the actual labels on all red–red forks of a path in prefix order.
The final even prefix contributes the newest fork at each recursive step. -/
def prefixChoices : (r : ℕ) → (Fin r → A) → Choices A (oddRedComb r)
  | 0, _ => PUnit.unit
  | r+1, a => ((prefixChoices r (Fin.init a), PUnit.unit, a (Fin.last r)), PUnit.unit, PUnit.unit)

/-- Reconstruct a labelled diagram tree directly from the fork choices of
`RedPowers`, with the same admissible output at each vertex. -/
noncomputable def choiceTree : (r : ℕ) → Choices A (oddRedComb r) → FusionProjection I (oddShape r) none
  | 0, _ => .leaf none
  | r+1, z => extendOdd I r z.1.2.2 (choiceTree r z.1.1)

theorem choiceTree_prefix (r : ℕ) (a : Fin r → A) :
    choiceTree I r (prefixChoices r a) = oddTree I r a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change extendOdd I r _ (choiceTree I r (prefixChoices r (Fin.init a))) = _
    rw [ih]
    rfl

omit [Group A] [Fintype A] in
/-- `oddRedEquiv` stores the newest channel first. Its coordinate at
`j.rev` is the paper's prefix coordinate `j`. -/
theorem oddRedEquiv_prefix (r : ℕ) (a : Fin r → A) (j : Fin r) :
    oddRedEquiv A r (prefixChoices r a) j.rev = a j := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.rev_last]
      rfl
    · rw [Fin.rev_castSucc]
      exact ih (Fin.init a) i

/-- Five red strands: the actual black roots after two and four leaves are
`a` and `b`, while the two coordinates returned by `oddRedEquiv` are `b,a`. -/
theorem five_prefix_order (a b : A) :
    let z := prefixChoices 2 ![a,b]
    choiceTree I 2 z = extendOdd I 1 b (extendOdd I 0 a (.leaf none)) ∧
      oddRedEquiv A 2 z 0 = b ∧ oddRedEquiv A 2 z 1 = a := by
  exact ⟨rfl,rfl,rfl⟩

private theorem odd_all (r : ℕ) {s : Option S} (p : FusionProjection I (oddShape r) s) :
    ∃ a : Fin r → A, (⟨s,p⟩ : FusionProjection.Labelled I _) = ⟨none,oddTree I r a⟩ := by
  induction r generalizing s with
  | zero => cases p with | leaf => exact ⟨Fin.elim0, rfl⟩
  | succ r ih =>
    cases p with
    | join p q z =>
      cases q
      cases p with
      | join p q b =>
        cases q
        obtain ⟨a,ha⟩ := ih p
        cases ha
        obtain ⟨b,hb⟩ := b
        simp [outputs,FusionRules.simple] at hb
        obtain ⟨x,rfl⟩ := hb
        obtain ⟨z,hz⟩ := z
        have hz' : z = none := by simpa [outputs,FusionRules.simple] using hz
        subst z
        refine ⟨Fin.snoc a x, ?_⟩
        rw [oddTree_snoc]
        rfl

private theorem even_all (r : ℕ) {s : Option S} (p : FusionProjection I (evenShape r) s) :
    ∃ t : A, ∃ a : Fin r → A, (⟨s,p⟩ : FusionProjection.Labelled I _) =
      ⟨some (I.incl t), evenTree I r t a⟩ := by
  cases p with
  | join p q z =>
    cases q
    obtain ⟨a,ha⟩ := odd_all I r p
    cases ha
    obtain ⟨z,hz⟩ := z
    simp [outputs,FusionRules.simple] at hz
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t,a,rfl⟩

private def leftChild {T U : FreeMagma (Option S)} :
    FusionProjection.Labelled I (.mul T U) → FusionProjection.Labelled I T
  | ⟨_,.join p _ _⟩ => ⟨_,p⟩

private theorem odd_injective (r : ℕ) : Function.Injective (oddTree I r) := by
  induction r with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ r ih =>
    intro a b h
    have hl := congrArg (fun p => leftChild I (⟨none,p⟩ :
        FusionProjection.Labelled I (oddShape (r+1)))) h
    have he : a (Fin.last r) = b (Fin.last r) :=
      I.incl_injective (Option.some.inj (congrArg Sigma.fst hl))
    have hh := congrArg (leftChild I) hl
    have hi : Fin.init a = Fin.init b := ih ((Sigma.mk.inj hh).2 |> eq_of_heq)
    exact (Fin.snoc_init_self a).symm.trans (by rw [hi,he,Fin.snoc_init_self])

private theorem even_injective (r : ℕ) (t : A) : Function.Injective (evenTree I r t) := by
  intro a b h
  have hl := congrArg (fun p => leftChild I (⟨some (I.incl t),p⟩ :
      FusionProjection.Labelled I (evenShape r))) h
  exact odd_injective I r ((Sigma.mk.inj hl).2 |> eq_of_heq)

noncomputable def oddTreeEquiv (r : ℕ) : (Fin r → A) ≃ FusionProjection I (oddShape r) none :=
  Equiv.ofBijective (oddTree I r) ⟨odd_injective I r, fun p => by
    obtain ⟨a,h⟩ := odd_all I r p
    exact ⟨a,(eq_of_heq (Sigma.mk.inj h).2).symm⟩⟩

noncomputable def evenTreeEquiv (r : ℕ) (t : A) :
    (Fin r → A) ≃ FusionProjection I (evenShape r) (some (I.incl t)) :=
  Equiv.ofBijective (evenTree I r t) ⟨even_injective I r t, fun p => by
    obtain ⟨t',a,h⟩ := even_all I r p
    obtain rfl := I.incl_injective (Option.some.inj (congrArg Sigma.fst h))
    exact ⟨a,(eq_of_heq (Sigma.mk.inj h).2).symm⟩⟩

variable {k : Type*} [Field k] [Fintype S] {I} (D : Relations I k)

noncomputable def oddIndexEquiv (r : ℕ) :
    (Fin r → A) ≃ (fixedComb D).Index (oddWord r) none :=
  (oddTreeEquiv I r).trans <| Equiv.cast (congrArg (fun T => FusionProjection I T none) (oddShape_comb r).symm)

noncomputable def evenIndexEquiv (r : ℕ) (t : A) :
    (Fin r → A) ≃ (fixedComb D).Index (evenWord r) (some (I.incl t)) :=
  (evenTreeEquiv I r t).trans <| Equiv.cast
    (congrArg (fun T => FusionProjection I T (some (I.incl t))) (evenShape_comb r).symm)

omit [Fintype S] in
private theorem cast_inclusion {s : Option S} {T T' : FreeMagma (Option S)} (h : T = T')
    {W : Word S} (hw : fusionWord T' = W) (p : FusionProjection I T s) :
    castQ (R := D) rfl hw ((Equiv.cast (congrArg (fun t => FusionProjection I t s) h) p).includeTree D) =
      castQ rfl ((congrArg fusionWord h).trans hw) (p.includeTree D) := by
  cases h
  rfl

theorem oddIndex_J (r : ℕ) (a : Fin r → A) :
    (fixedComb D).J (oddIndexEquiv D r a) =
      castQ rfl (oddShape_word r) ((oddTree I r a).includeTree D) :=
  cast_inclusion D (oddShape_comb r).symm (Word.leftComb_word _) _

theorem evenIndex_J (r : ℕ) (t : A) (a : Fin r → A) :
    (fixedComb D).J (evenIndexEquiv D r t a) =
      castQ rfl (evenShape_word r) ((evenTree I r t a).includeTree D) :=
  cast_inclusion D (evenShape_comb r).symm (Word.leftComb_word _) _

theorem odd_other_empty (r : ℕ) (s : Option S) (h : s ≠ none) :
    IsEmpty ((fixedComb D).Index (oddWord r) s) := by
  constructor
  intro p
  change FusionProjection I (oddWord r).leftComb s at p
  rw [oddShape_comb] at p
  obtain ⟨a,ha⟩ := odd_all I r p
  exact h (congrArg Sigma.fst ha)

theorem even_other_empty (r : ℕ) (s : Option S) (h : ¬ ∃ t : A, some (I.incl t) = s) :
    IsEmpty ((fixedComb D).Index (evenWord r) s) := by
  constructor
  intro p
  change FusionProjection I (evenWord r).leftComb s at p
  rw [evenShape_comb] at p
  obtain ⟨t,a,ha⟩ := even_all I r p
  exact h ⟨t,(congrArg Sigma.fst ha).symm⟩

end TYSemigroups.Diagram.RedPath
