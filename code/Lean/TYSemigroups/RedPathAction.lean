import TYSemigroups.RedPathBoundary
import TYSemigroups.RedPathExtension
import TYSemigroups.RedPathSteps

/-! Lemma 6B.3 in the diagram quotient. A one-strand extension retains
the action at each old site. The two terminal formulas close the induction. -/

namespace TYSemigroups.Diagram.RedPath

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "Jₑ" => (fun r t a => CombFamily.J (fixedComb D) (evenIndexEquiv D r t a))
local notation "Jₒ" => (fun r a => CombFamily.J (fixedComb D) (oddIndexEquiv D r a))

private abbrev EvenAction (r : ℕ) :=
  ∀ (i : Fin (2*r+1)) (x t : A) (a : Fin r → A),
    compQ D (Jₑ r t a) (RedSites.u D χ (2*r) i x) =
      actionWeight χ t a i.val x • Jₑ r t (actionTarget a i.val x)

private abbrev OddAction (r : ℕ) :=
  ∀ (i : Fin (2*r+2)) (x : A) (a : Fin (r+1) → A),
    compQ D (Jₒ (r+1) a) (RedSites.u D χ (2*r+1) i x) =
      actionWeight χ 1 a i.val x • Jₒ (r+1) (actionTarget a i.val x)

include hτ in
private theorem odd_of_even (r : ℕ) (prev : EvenAction I χ (τ := τ) r) : OddAction I χ (τ := τ) r := by
  intro i x a
  refine Fin.snocCases (fun b t => ?_) a
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.val_last, actionTarget_last_shift, actionWeight,
      if_neg (show (2*r+1)%2 ≠ 0 by omega),one_smul]
    exact odd_action_last I χ hτ r b t x
  · simp only [Fin.coe_castSucc, actionWeight_snoc, actionTarget_snoc]
    exact even_to_odd_action I χ r t b _ j x _ (prev j x t b)

include hτ in
private theorem even_of_odd (r : ℕ) (prev : OddAction I χ (τ := τ) r) : EvenAction I χ (τ := τ) (r+1) := by
  intro i x t a
  refine Fin.lastCases ?_ (fun j => ?_) (i : Fin ((2*r+2)+1))
  · refine Fin.snocCases (fun p b => ?_) a
    simp only [Fin.val_last, Nat.mul_succ, actionWeight_last_clock,actionTarget,
      if_pos (show (2*r+2)%2 = 0 by omega)]
    exact even_action_last I χ hτ r p b t x
  · simp only [Fin.coe_castSucc,actionWeight_interior]
    exact odd_to_even_action I χ r t a _ j x _ (prev j x a)

include hτ in
/-- Lemma 6B.3 on every even red power, including the binary word. Each block
has fixed endpoint `t` and freely varying earlier prefixes `a`. -/
theorem even_action (r : ℕ) (i : Fin (2*r+1)) (x t : A) (a : Fin r → A) :
    compQ D (Jₑ r t a) (RedSites.u D χ (2*r) i x) =
      actionWeight χ t a i.val x • Jₑ r t (actionTarget a i.val x) := by
  suffices EvenAction I χ (τ := τ) r from this i x t a
  clear i x t a
  induction r with
  | zero =>
    intro i x t a
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    simpa [actionWeight,actionTarget,RedClock.prefixLabel] using even_action_two I χ (τ := τ) t a x
  | succ r ih => exact even_of_odd I χ hτ r (odd_of_even I χ hτ r ih)

include hτ in
/-- Lemma 6B.3 on every odd red power with an adjacent pair. Prefixes from the
two-strand root onward are stored in increasing order. -/
theorem odd_action (r : ℕ) (i : Fin (2*r+2)) (x : A) (a : Fin (r+1) → A) :
    compQ D (Jₒ (r+1) a) (RedSites.u D χ (2*r+1) i x) =
      actionWeight χ 1 a i.val x • Jₒ (r+1) (actionTarget a i.val x) :=
  odd_of_even I χ hτ r (even_action I χ hτ r) i x a

end TYSemigroups.Diagram.RedPath
