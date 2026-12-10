import TYSemigroups.BlackPresentation

/-! # Erasing only the global unit in a black word (§2C)

A reduced boundary is a list of nonunit letters, including the empty list.
Erasure from a positive representative to the positive representative of its
reduced word uses only binary vertices incident to the global unit. -/
namespace TYSemigroups.BlackPresentation
namespace Reduced
open CategoryTheory
noncomputable section
variable {S : Type*} [Monoid S]
open scoped Classical

abbrev Letter (S : Type*) [Monoid S] := {s : S // s ≠ 1}
abbrev Boundary (S : Type*) [Monoid S] := List (Letter S)

def strand (a : S) : Boundary S := if h : a = 1 then [] else [⟨a,h⟩]

def eraseList (u : List S) : Boundary S := u.flatMap strand
def erase (u : Word S) : Boundary S := eraseList (u.head :: u.tail)

def rep : Boundary S → Word S
  | [] => Word.one 1
  | a::as => ⟨a.val, as.map Subtype.val⟩

@[simp] theorem erase_rep (u : Boundary S) : erase (rep u) = u := by
  have keep (l : Boundary S) : eraseList (l.map Subtype.val) = l := by
    induction l with
    | nil => rfl
    | cons a as ih =>
      change strand a.val ++ eraseList (as.map Subtype.val) = _
      simp only [strand, dif_neg a.property, List.singleton_append, ih]
  cases u with
  | nil => simp [erase, rep, Word.one, eraseList, strand]
  | cons a as => exact keep (a::as)

@[simp] theorem erase_join (u v : Word S) : erase (u.join v) = erase u ++ erase v := by
  change eraseList ((u.head::u.tail) ++ (v.head::v.tail)) = _
  simp only [eraseList, List.flatMap_append]; rfl

/-- A sequence of cancellations of the global-unit strand. Both orientations
of the resulting isomorphism consist of the actual prescribed vertices. -/
inductive Reduction : Word S → Word S → Type _ where
  | same {u v : Word S} (h : u = v) : Reduction u v
  | left (a : S) (z : List S) : Reduction ⟨1,a::z⟩ ⟨a,z⟩
  | right (a : S) (z : List S) : Reduction ⟨a,1::z⟩ ⟨a,z⟩
  | under (s : S) {u v : Word S} : Reduction u v → Reduction (u.pre s) (v.pre s)
  | thenDo {u v w : Word S} : Reduction u v → Reduction v w → Reduction u w

namespace Reduction
def forward {u v : Word S} : Reduction u v → Walk u v
  | .same h => Walk.transport h
  | .left a z => (merge (.first 1 a z)).append (Walk.transport (by rw [one_mul]))
  | .right a z => (merge (.first a 1 z)).append (Walk.transport (by rw [mul_one]))
  | .under s h => h.forward.pre s
  | .thenDo h h' => h.forward.append h'.forward

def backward {u v : Word S} : Reduction u v → Walk v u
  | .same h => Walk.transport h.symm
  | .left a z => (Walk.transport (by rw [one_mul])).append (split (.first 1 a z))
  | .right a z => (Walk.transport (by rw [mul_one])).append (split (.first a 1 z))
  | .under s h => h.backward.pre s
  | .thenDo h h' => h'.backward.append h.backward
end Reduction

private def joinLetter (a : S) (v : Boundary S) :
    Reduction ((rep v).pre a) (rep (strand a ++ v)) := by
  by_cases h : a = 1
  · subst a
    simp only [strand, dif_pos rfl, List.nil_append]
    exact .left _ _
  · simp only [strand, dif_neg h, List.singleton_append]
    cases v with
    | nil => exact .right a []
    | cons b bs => exact .same rfl

/-- A contraction from a positive word to its reduced representative. All
binary vertices used in this term have a global-unit input. -/
def eraseVertices : (u : Word S) → Reduction u (rep (erase u))
  | ⟨a,[]⟩ => .same (by by_cases h : a = 1 <;> simp [erase, eraseList, strand, h, rep, Word.one])
  | ⟨a,b::bs⟩ => .thenDo (.under a (eraseVertices ⟨b,bs⟩)) (joinLetter a _)

end
end Reduced
end TYSemigroups.BlackPresentation
