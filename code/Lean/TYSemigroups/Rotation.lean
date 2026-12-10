import TYSemigroups.FusionTree
import Mathlib.Algebra.Free
import Mathlib.Logic.Relation

/-!
# Rotations of bracketed boundary words

The combinatorial step of Lemma 5C.3: binary rotations at any subtree connect
exactly the bracketings with the same ordered leaves. A leaf retains both its
colour and its label. The statement concerns shapes; it does not assign a
recoupling matrix to a rotation.
-/

namespace TYSemigroups.FusionTree

variable {X : Type*}

/-- A single reassociation at any subtree of a nonempty labelled tree. -/
inductive Rotation : FreeMagma X → FreeMagma X → Prop where
  | root (x y z) : Rotation ((x * y) * z) (x * (y * z))
  | inLeft {x y} (h : Rotation x y) (z) : Rotation (x * z) (y * z)
  | inRight (z) {x y} (h : Rotation x y) : Rotation (z * x) (z * y)

theorem Rotation.preservesWord {x y : FreeMagma X} (h : Rotation x y) :
    FreeMagma.toFreeSemigroup x = FreeMagma.toFreeSemigroup y := by
  induction h with
  | root => simp [mul_assoc]
  | inLeft _ _ ih => simp [ih]
  | inRight _ _ ih => simp [ih]

/-- Quotienting the free magma by rotations gives nonempty ordered words.
Mathlib's two generating associativity moves are both permitted subtree rotations. -/
theorem rotations_iff_word_eq {x y : FreeMagma X} :
    Relation.EqvGen Rotation x y ↔ FreeMagma.toFreeSemigroup x = FreeMagma.toFreeSemigroup y := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact h.preservesWord
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have hq : Magma.AssocQuotient.of x = Magma.AssocQuotient.of y :=
      (FreeMagmaAssocQuotientEquiv X).injective h
    apply Relation.EqvGen.mono _ (Quot.eqvGen_exact hq)
    rintro _ _ (⟨a, b, c⟩ | ⟨d, a, b, c⟩)
    · exact .root a b c
    · exact .inRight d (.root a b c)

/-- Erase internal colours and retain the bracketed boundary of a fusion tree. -/
def bracketing {S : Type*} : {c : Colour} → (t : Shape c) →
    Boundary S t → FreeMagma (Σ c, Label S c)
  | _, .leaf c, b => .of ⟨c, b⟩
  | _, .join l r, b => bracketing l b.1 * bracketing r b.2

/-- The ordered nonempty boundary word, independent of inner brackets. -/
def boundaryWord {S : Type*} {c : Colour} (t : Shape c) (b : Boundary S t) :
    FreeSemigroup (Σ p, Label S p) :=
  FreeMagma.toFreeSemigroup (bracketing t b)

theorem rotations_iff_boundaryWord_eq {S : Type*} {c d : Colour}
    (t : Shape c) (u : Shape d) (b : Boundary S t) (b' : Boundary S u) :
    Relation.EqvGen Rotation (bracketing t b) (bracketing u b') ↔
      boundaryWord t b = boundaryWord u b' :=
  rotations_iff_word_eq

end TYSemigroups.FusionTree
