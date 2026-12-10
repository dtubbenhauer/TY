import TYSemigroups.FusionTree
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Comb channels for powers of the red simple

Proposition 5E.1 counts the copies of each simple in a pure-red word. We
enumerate the actual channel choices of the fixed left comb and its fibres at
each root. The result on endomorphism algebras also uses the tree-basis theorem.
-/

namespace TYSemigroups.FusionTree

universe u v

/-- The left comb on `2*r+1` red leaves. -/
def oddRedComb : ℕ → Shape .red
  | 0 => .leaf .red
  | r+1 => .join (.join (oddRedComb r) (.leaf .red)) (.leaf .red)

/-- The left comb on `2*r+2` red leaves. -/
def evenRedComb (r : ℕ) : Shape .black := .join (oddRedComb r) (.leaf .red)

/-- The number of leaves counts tensor factors before evaluating the tree. -/
def leafCount : {c : Colour} → Shape c → ℕ
  | _, .leaf _ => 1
  | _, .join l r => leafCount l + leafCount r

@[simp] theorem leafCount_oddRed (r : ℕ) : leafCount (oddRedComb r) = 2*r+1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change leafCount (oddRedComb r) + 1 + 1 = _
    rw [ih, Nat.mul_succ]

@[simp] theorem leafCount_evenRed (r : ℕ) : leafCount (evenRedComb r) = 2*r+2 := by
  change leafCount (oddRedComb r) + 1 = _
  rw [leafCount_oddRed]

variable (A : Type u)

/-- One pair of added leaves contributes its red-red channel. -/
private def oddStep (r : ℕ) :
    Choices A (oddRedComb (r+1)) ≃ A × Choices A (oddRedComb r) where
  toFun x := (x.1.2.2, x.1.1)
  invFun x := ((x.2, PUnit.unit, x.1), PUnit.unit, PUnit.unit)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Enumerate the channels of an odd red comb by its free group labels. -/
def oddRedEquiv : (r : ℕ) → Choices A (oddRedComb r) ≃ (Fin r → A)
  | 0 => by
    change PUnit ≃ (Fin 0 → A)
    exact Equiv.ofUnique _ _
  | r+1 => (oddStep A r).trans <|
      ((Equiv.refl A).prodCongr (oddRedEquiv r)).trans (Fin.consEquiv fun _ => A)

variable {A} {S : Type v} [Mul S]

/-- At an even root, the label on the last red-red fork is prescribed, while
all earlier channel choices remain free. -/
def evenRedEquiv (ι : A → S) (hi : Function.Injective ι) (r : ℕ)
    (b : Boundary S (evenRedComb r)) (a : A) :
    {x : Choices A (evenRedComb r) // root ι _ b x = ι a} ≃ (Fin r → A) :=
  Equiv.trans {
    toFun := fun x => x.val.1
    invFun := fun y => ⟨(y, PUnit.unit, a), rfl⟩
    left_inv := by
      rintro ⟨⟨y, p, k⟩, h⟩
      change ι k = ι a at h
      cases hi h
      rfl
    right_inv := fun _ => rfl
  } (oddRedEquiv A r)

/-- No even red comb can end in a black label outside the image of the ideal. -/
theorem evenRed_outside (ι : A → S) (r : ℕ) (b : Boundary S (evenRedComb r))
    {s : S} (hs : s ∉ Set.range ι) :
    IsEmpty {x : Choices A (evenRedComb r) // root ι _ b x = s} :=
  ⟨fun x => hs ⟨x.val.2.2, x.property⟩⟩

/-- The odd root is necessarily red, so fixing it leaves the choices unrestricted. -/
def oddRedRootEquiv (ι : A → S) (r : ℕ) (b : Boundary S (oddRedComb r))
    (m : Label S .red) :
    {x : Choices A (oddRedComb r) // root ι _ b x = m} ≃ (Fin r → A) :=
  (Equiv.subtypeUnivEquiv (fun _ => Subsingleton.elim _ _)).trans (oddRedEquiv A r)

/-- The odd-root multiplicity in Proposition 5E.1, also valid for one red leaf. -/
theorem card_oddRed [Fintype A] (ι : A → S) (r : ℕ) (b : Boundary S (oddRedComb r))
    (m : Label S .red) :
    Nat.card {x : Choices A (oddRedComb r) // root ι _ b x = m} = Fintype.card A ^ r := by
  rw [Nat.card_congr (oddRedRootEquiv ι r b m), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

/-- The even-root multiplicity in Proposition 5E.1, indexed starting at two red leaves. -/
theorem card_evenRed [Fintype A] (ι : A → S) (hi : Function.Injective ι) (r : ℕ)
    (b : Boundary S (evenRedComb r)) (a : A) :
    Nat.card {x : Choices A (evenRedComb r) // root ι _ b x = ι a} = Fintype.card A ^ r := by
  rw [Nat.card_congr (evenRedEquiv ι hi r b a), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

/-- Admissible labellings of a fixed tree at one prescribed root. -/
abbrev RootChannels (ι : A → S) {c : Colour} (t : Shape c) (b : Boundary S t)
    (x : Label S c) := {z : Choices A t // root ι t b z = x}

/-- Number of same-root tree pairs from one odd red power to another. -/
theorem card_oddRed_pairs [Fintype A] (ι : A → S) (r s : ℕ)
    (b : Boundary S (oddRedComb r)) (b' : Boundary S (oddRedComb s))
    (m : Label S .red) :
    Nat.card (RootChannels ι _ b m × RootChannels ι _ b' m) =
      Fintype.card A ^ (r + s) := by
  rw [Nat.card_prod, pow_add]
  exact congrArg₂ (· * ·) (card_oddRed ι r b m) (card_oddRed ι s b' m)

/-- Number of same-root tree pairs from one positive even red power to another.
The leading factor counts the common root. Labels outside the embedded ideal
do not occur by `evenRed_outside`. -/
theorem card_evenRed_pairs [Fintype A] (ι : A → S) (hi : Function.Injective ι) (r s : ℕ)
    (b : Boundary S (evenRedComb r)) (b' : Boundary S (evenRedComb s)) :
    Nat.card (Σ a : A, RootChannels ι _ b (ι a) × RootChannels ι _ b' (ι a)) =
      Fintype.card A ^ (r + s + 1) := by
  let e := Equiv.sigmaEquivProdOfEquiv (fun a =>
    (evenRedEquiv ι hi r b a).prodCongr (evenRedEquiv ι hi s b' a))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, pow_succ, pow_add, Nat.mul_comm]

end TYSemigroups.FusionTree
