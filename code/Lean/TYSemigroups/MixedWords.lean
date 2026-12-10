import TYSemigroups.RedPowers
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Channel counts for mixed words (Proposition 5E.3)

A red-red fork contributes an independent choice in the embedded group. At an
even output with a red leaf, multiplication by a group element changes the
root bijectively. This counts the fixed-root labellings for every bracketing.
-/

namespace TYSemigroups.FusionTree

/-- Number of red leaves in a word. -/
def redCount : {c : Colour} → Shape c → ℕ
  | _, .leaf .black => 0
  | _, .leaf .red => 1
  | _, .join l r => redCount l + redCount r

/-- Number of forks where two red strands fuse. -/
def redForks : {c : Colour} → Shape c → ℕ
  | _, .leaf _ => 0
  | _, .join (p := p) (q := q) l r =>
      redForks l + redForks r + (if p = .red ∧ q = .red then 1 else 0)

theorem redCount_eq {c : Colour} (t : Shape c) :
    redCount t = 2 * redForks t + (if c = .red then 1 else 0) := by
  induction t with
  | leaf c => cases c <;> rfl
  | @join p q l r hl hr =>
    cases p <;> cases q <;>
      simp_all [redCount, redForks, Colour.fuse] <;> omega

theorem redForks_eq_half {c : Colour} (t : Shape c) : redForks t = redCount t / 2 := by
  rw [redCount_eq]
  cases c <;> simp
  omega

theorem hasRed_iff {c : Colour} (t : Shape c) : HasRed t ↔ 0 < redCount t := by
  induction t with
  | leaf c => cases c <;> simp [HasRed, redCount]
  | join l r hl hr => simp [HasRed, redCount, hl, hr, Nat.add_pos_iff_pos_or_pos]

theorem card_choices (A : Type*) [Fintype A] {c : Colour} (t : Shape c) :
    Nat.card (Choices A t) = Fintype.card A ^ redForks t := by
  induction t with
  | leaf c => simp [Choices, redForks, Nat.card_eq_fintype_card]
  | @join p q l r hl hr =>
    cases p <;> cases q <;>
      simp [Choices, redForks, Fork, Nat.card_prod, hl, hr, Nat.card_eq_fintype_card,
        pow_add, mul_assoc]

/-- Multiplication along an all-black nonempty tree. -/
def allBlackProduct {S : Type*} [Mul S] :
    {c : Colour} → (t : Shape c) → Boundary S t → (¬ HasRed t) → S
  | _, .leaf .black, b, _ => b
  | _, .leaf .red, _, h => False.elim (h trivial)
  | _, .join l r, b, h => allBlackProduct l b.1 (fun h' => h (.inl h')) *
      allBlackProduct r b.2 (fun h' => h (.inr h'))

private theorem hasRed_of_redRoot (t : Shape .red) : HasRed t := by
  apply (hasRed_iff _).mpr
  rw [redCount_eq]
  simp

private def blackLabel {S : Type*} : (c : Colour) → S → Label S c
  | .black, a => a
  | .red, _ => PUnit.unit

private theorem root_allBlack {S A : Type*} [Mul S] (ι : A → S) {c : Colour} (t : Shape c)
    (b : Boundary S t) (h : ¬ HasRed t) (z : Choices A t) :
    root ι t b z = blackLabel c (allBlackProduct t b h) := by
  induction t with
  | leaf c => cases c with
    | black => rfl
    | red => exact (h trivial).elim
  | @join p q l r hl hr =>
    cases p <;> cases q
    · change root ι l b.1 z.1 * root ι r b.2 z.2.1 = _
      rw [hl _ (fun h' => h (.inl h')), hr _ (fun h' => h (.inr h'))]
      rfl
    · exact (h (.inr (hasRed_of_redRoot _))).elim
    · exact (h (.inl (hasRed_of_redRoot _))).elim
    · exact (h (.inl (hasRed_of_redRoot _))).elim

/-- An all-black word has just one labelling, at its ordinary semigroup product. -/
theorem card_allBlack {S A : Type*} [Mul S] [DecidableEq S] [Fintype A] (ι : A → S)
    (t : Shape .black) (b : Boundary S t) (h : ¬ HasRed t) (s : S) :
    Nat.card (RootChannels ι t b s) = if allBlackProduct t b h = s then 1 else 0 := by
  have hz : redCount t = 0 := Nat.eq_zero_of_not_pos (fun hp => h ((hasRed_iff t).2 hp))
  by_cases hs : allBlackProduct t b h = s
  · rw [if_pos hs]
    let e : RootChannels ι t b s ≃ Choices A t := Equiv.subtypeUnivEquiv
      (fun z => (root_allBlack ι t b h z).trans hs)
    rw [Nat.card_congr e, card_choices, redForks_eq_half, hz]
    simp
  · rw [if_neg hs]
    haveI : IsEmpty (RootChannels ι t b s) :=
      ⟨fun z => hs ((root_allBlack ι t b h z.1).symm.trans z.2)⟩
    simp

universe u v
variable {A : Type u} [CommGroup A]

private def scaleLabel (g : A) : (c : Colour) → Label A c → Label A c
  | .red, a => a
  | .black, a => g * a

private theorem exists_root_shift {c : Colour} (t : Shape c) (b : Boundary A t)
    (h : HasRed t) (g : A) :
    ∃ e : Equiv.Perm (Choices A t), ∀ z,
      root id t b (e z) = scaleLabel g c (root id t b z) := by
  induction t with
  | leaf c =>
    cases c with
    | red => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | black => exact h.elim
  | @join p q l r hl hr =>
    cases p <;> cases q
    · rcases h with h | h
      · obtain ⟨el, he⟩ := hl b.1 h
        exact ⟨el.prodCongr (Equiv.refl _), fun z => by
          change root id l b.1 (el z.1) * root id r b.2 z.2.1 = _
          rw [he]
          exact mul_assoc _ _ _⟩
      · obtain ⟨er, he⟩ := hr b.2 h
        exact ⟨(Equiv.refl _).prodCongr (er.prodCongr (Equiv.refl _)), fun z => by
          change root id l b.1 z.1 * root id r b.2 (er z.2.1) = _
          rw [he]
          exact mul_left_comm _ _ _⟩
    · exact ⟨Equiv.refl _, fun _ => rfl⟩
    · exact ⟨Equiv.refl _, fun _ => rfl⟩
    · exact ⟨(Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.mulLeft g : A ≃ A)), fun _ => rfl⟩

private noncomputable def localFibreEquiv (t : Shape .black) (b : Boundary A t)
    (h : HasRed t) (a d : A) : RootChannels id t b a ≃ RootChannels id t b d := by
  let g := d * a⁻¹
  let e := Classical.choose (exists_root_shift t b h g)
  have he := Classical.choose_spec (exists_root_shift t b h g)
  refine e.subtypeEquiv (fun z => ?_)
  change root id t b z = a ↔ root id t b (e z) = d
  rw [he]
  change root id t b z = a ↔ (d * a⁻¹) * root id t b z = d
  rw [mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm (a := a)]

/-- A fixed local even-root channel has one fewer free group label than all choices. -/
theorem card_mixed_black [Fintype A] {S : Type v} [Semigroup S] (I : GroupIdeal A S)
    (t : Shape .black) (b : Boundary S t) (a : A) (h : HasRed t) :
    Nat.card (RootChannels I.incl t b (I.incl a)) = Fintype.card A ^ (redForks t - 1) := by
  let b' := mapBoundary I.retraction t b
  refine (Nat.card_congr (rootChannelEquiv I t b a h)).trans ?_
  change Nat.card (RootChannels id t b' a) = _
  let e : Choices A t ≃ A × RootChannels id t b' a :=
    (Equiv.sigmaFiberEquiv (root id t b')).symm.trans
      (Equiv.sigmaEquivProdOfEquiv (fun d => localFibreEquiv t b' h d a))
  have hc := (card_choices A t).symm.trans (Nat.card_congr e)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := A)] at hc
  have hf : 0 < redForks t := by
    have hpos := (hasRed_iff t).mp h
    rw [redCount_eq] at hpos
    simp at hpos
    omega
  have hsucc : redForks t = (redForks t - 1) + 1 := by omega
  conv_lhs at hc => rw [hsucc, pow_succ, Nat.mul_comm]
  exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos hc).symm

/-- A fixed red root adds no constraint on the internal channels. -/
theorem card_mixed_red [Fintype A] {S : Type v} [Semigroup S] (I : GroupIdeal A S)
    (t : Shape .red) (b : Boundary S t) (m : Label S .red) :
    Nat.card (RootChannels I.incl t b m) = Fintype.card A ^ redForks t := by
  let e : RootChannels I.incl t b m ≃ Choices A t :=
    Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)
  exact (Nat.card_congr e).trans (card_choices A t)

end TYSemigroups.FusionTree
