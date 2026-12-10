import TYSemigroups.GroupIdeal
import Mathlib.Logic.Equiv.Basic

/-!
# Admissible channels under the retraction

For the multiplicity-one rules (3C.6), a bracketing and the colours of its
leaves determine every edge colour. Each red-red vertex carries one choice in
the group ideal. All other vertices have a unique channel. Boundary labels are
supplied separately, so projecting labels never identifies different source
words. This module deals with channel indices, before choosing any associators.
-/

namespace TYSemigroups.FusionTree

inductive Colour where
  | black | red
  deriving DecidableEq, Repr

/-- Output colour of a binary fusion. -/
def Colour.fuse : Colour → Colour → Colour
  | .black, c => c
  | .red, .black => .red
  | .red, .red => .black

/-- A nonempty planar binary tree with coloured leaves. -/
inductive Shape : Colour → Type where
  | leaf (c : Colour) : Shape c
  | join {p q : Colour} (l : Shape p) (r : Shape q) : Shape (p.fuse q)

universe u v w

/-- The red simple has no black label. -/
abbrev Label (S : Type u) : Colour → Type u
  | .black => S
  | .red => PUnit

/-- A red-red fusion chooses its output in the ideal. -/
def Fork (A : Type u) : Colour → Colour → Type u
  | .red, .red => A
  | _, _ => PUnit

/-- The original ordered leaf labels, stored according to the given bracketing. -/
def Boundary (S : Type u) : {c : Colour} → Shape c → Type u
  | _, .leaf c => Label S c
  | _, .join l r => Boundary S l × Boundary S r

/-- All choices of internal channels, with the root initially unrestricted. -/
def Choices (A : Type u) : {c : Colour} → Shape c → Type u
  | _, .leaf _ => PUnit
  | _, .join (p := p) (q := q) l r => Choices A l × Choices A r × Fork A p q

def mapLabel {S : Type u} {T : Type v} (f : S → T) :
    (c : Colour) → Label S c → Label T c
  | .black, x => f x
  | .red, _ => PUnit.unit

def mapBoundary {S : Type u} {T : Type v} (f : S → T) :
    {c : Colour} → (t : Shape c) → Boundary S t → Boundary T t
  | _, .leaf c, b => mapLabel f c b
  | _, .join l r, b => (mapBoundary f l b.1, mapBoundary f r b.2)

/-- Output label at one vertex of the fusion tree. -/
def fuseLabel {A : Type u} {S : Type v} [Mul S] (ι : A → S) :
    (p q : Colour) → Label S p → Label S q → Fork A p q → Label S (p.fuse q)
  | .black, .black, x, y, _ => x * y
  | .black, .red, _, _, _ => PUnit.unit
  | .red, .black, _, _, _ => PUnit.unit
  | .red, .red, _, _, a => ι a

/-- Evaluate the root in the ambient semigroup; red-red channels use the embedding. -/
def root {A : Type u} {S : Type v} [Mul S] (ι : A → S) :
    {c : Colour} → (t : Shape c) → Boundary S t → Choices A t → Label S c
  | _, .leaf _, b, _ => b
  | _, .join (p := p) (q := q) l r, b, z =>
    fuseLabel ι p q (root ι l b.1 z.1) (root ι r b.2 z.2.1) z.2.2

private theorem map_fuseLabel {A : Type u} {S : Type v} {T : Type w}
    [Mul S] [Mul T] (f : S →ₙ* T) (ι : A → S) (j : A → T)
    (comm : ∀ a, f (ι a) = j a) (p q : Colour)
    (x : Label S p) (y : Label S q) (a : Fork A p q) :
    mapLabel f (p.fuse q) (fuseLabel ι p q x y a) =
      fuseLabel j p q (mapLabel f p x) (mapLabel f q y) a := by
  cases p <;> cases q
  · exact f.map_mul _ _
  · rfl
  · rfl
  · exact comm _

/-- Relabelling is compatible with the root of every binary fusion tree. -/
theorem map_root {A : Type u} {S : Type v} {T : Type w}
    [Mul S] [Mul T] (f : S →ₙ* T) (ι : A → S) (j : A → T)
    (comm : ∀ a, f (ι a) = j a) {c : Colour} (t : Shape c)
    (b : Boundary S t) (z : Choices A t) :
    mapLabel f c (root ι t b z) = root j t (mapBoundary f t b) z := by
  induction t with
  | leaf => rfl
  | join l r hl hr =>
    dsimp only [root, mapBoundary]
    rw [map_fuseLabel f ι j comm, hl, hr]

def HasRed : {c : Colour} → Shape c → Prop
  | _, .leaf .red => True
  | _, .leaf .black => False
  | _, .join l r => HasRed l ∨ HasRed r

/-- In the red sector the only black outputs are ideal labels. -/
def LocalLabel {A : Type u} {S : Type v} (ι : A → S) : (c : Colour) → Label S c → Prop
  | .black, x => ∃ a, ι a = x
  | .red, _ => True

private theorem local_fuse {A : Type u} {S : Type v} [Group A] [Semigroup S]
    (I : GroupIdeal A S) (p q : Colour) (x : Label S p) (y : Label S q)
    (a : Fork A p q) (h : LocalLabel I.incl p x ∨ LocalLabel I.incl q y) :
    LocalLabel I.incl (p.fuse q) (fuseLabel I.incl p q x y a) := by
  cases p <;> cases q
  · rcases h with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact hb ▸ I.right_closed b y
    · exact hb ▸ I.left_closed x b
  · trivial
  · trivial
  · exact ⟨a, rfl⟩

/-- Any tree with a red input has its root in the full local set of labels. -/
theorem root_local_of_hasRed {A : Type u} {S : Type v} [Group A] [Semigroup S]
    (I : GroupIdeal A S) {c : Colour} (t : Shape c) (b : Boundary S t)
    (z : Choices A t) (h : HasRed t) : LocalLabel I.incl c (root I.incl t b z) := by
  induction t with
  | leaf c => cases c with
    | black => exact h.elim
    | red => trivial
  | join l r hl hr =>
    apply local_fuse
    rcases h with h | h
    · exact Or.inl (hl _ _ h)
    · exact Or.inr (hr _ _ h)

private theorem project_eq_iff {A : Type u} {S : Type v} [Group A] [Semigroup S]
    (I : GroupIdeal A S) (c : Colour) (x : Label S c) (a : Label A c)
    (hx : LocalLabel I.incl c x) :
    mapLabel I.retraction c x = a ↔ x = mapLabel I.incl c a := by
  cases c with
  | black =>
    obtain ⟨g, rfl⟩ := hx
    change I.retraction (I.incl g) = a ↔ I.incl g = I.incl a
    rw [I.retraction_incl]
    exact ⟨congrArg I.incl, fun h => I.incl_injective h⟩
  | red => exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- Channel transfer in Proposition 5A.2. For a tree with at least one red leaf,
fix a local root. Ambient and projected fusion paths are in bijection, keeping
every red-red channel choice. The ambient boundary `b` stays fixed. -/
def rootChannelEquiv {A : Type u} {S : Type v} [Group A] [Semigroup S]
    (I : GroupIdeal A S) {c : Colour} (t : Shape c) (b : Boundary S t)
    (a : Label A c) (h : HasRed t) :
    {z : Choices A t // root I.incl t b z = mapLabel I.incl c a} ≃
    {z : Choices A t // root id t (mapBoundary I.retraction t b) z = a} := by
  apply Equiv.subtypeEquivRight
  intro z
  rw [← map_root I.retraction I.incl id I.retraction_incl]
  exact (project_eq_iff I c _ a (root_local_of_hasRed I t b z h)).symm

end TYSemigroups.FusionTree
