import TYSemigroups.FixedBlockComposition

/-!
# Words with the global unit erased

The objects of the monoid convention in Definition 5B.6 are lists of
nonunit black labels and red labels. Their Hom-spaces use the diagram
quotient on representatives. The empty list is represented internally by
the global unit strand. This retains the ideal unit whenever it is proper.
-/

namespace TYSemigroups.Diagram

universe u v w

abbrev ErasedLetter (S : Type u) [One S] := {x : Option S // x ≠ some 1}
abbrev ErasedWord (S : Type u) [One S] := List (ErasedLetter S)

namespace ErasedWord

variable {S : Type u} [One S]

/-- Nonempty boundary used inside the presentation quotient. -/
def rep : ErasedWord S → Word S
  | [] => Word.one (some 1)
  | x :: xs => ⟨x.val, xs.map Subtype.val⟩

/-- A single label in the strict monoid convention. -/
noncomputable def strand (x : Option S) : ErasedWord S := by
  classical
  exact if h : x = some 1 then [] else [⟨x, h⟩]

@[simp] theorem strand_unit : strand (some (1 : S)) = [] := by simp [strand]

theorem strand_nonunit {x : Option S} (hx : x ≠ some 1) : strand x = [⟨x,hx⟩] := by
  simp [strand, hx]

@[simp] theorem rep_strand (x : Option S) : rep (strand x) = Word.one x := by
  by_cases hx : x = some 1
  · subst x
    rw [strand_unit]; rfl
  · rw [strand_nonunit hx]; rfl

/-- Erase precisely the copies of the global unit. -/
noncomputable def erase (w : List (Option S)) : ErasedWord S := w.flatMap strand

@[simp] theorem erase_append (u v : List (Option S)) : erase (u ++ v) = erase u ++ erase v := by
  simp [erase]

@[simp] theorem erase_cons (x : Option S) (xs : List (Option S)) :
    erase (x :: xs) = strand x ++ erase xs := rfl

@[simp] theorem erase_kept (u : ErasedWord S) : erase (u.map Subtype.val) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, erase_cons, strand_nonunit x.property, ih, List.singleton_append]

/-- Erasing the boundary of a representative returns the original word,
including the empty list. -/
@[simp] theorem erase_rep (u : ErasedWord S) : erase ((rep u).head :: (rep u).tail) = u := by
  cases u with
  | nil => simp [rep, Word.one, erase, strand]
  | cons x xs => exact erase_kept (x :: xs)

section Diagrams
variable {A : Type v} [Group A] [Monoid M] [Fintype A] {k : Type w} [Field k]
    {I : GroupIdeal A M} (R : Relations I k)

abbrev Hom (U V : ErasedWord M) := Diagram.Hom R (rep U) (rep V)

/-- Objects keep the coefficients and presentation relations as type parameters. -/
structure Object (R : Relations I k) where
  word : ErasedWord M

open CategoryTheory

noncomputable instance category : Category (Object R) where
  Hom X Y := Hom R X.word Y.word
  id X := ofRaw R (Raw.id (rep X.word))
  comp f g := compQ R f g
  id_comp := compQ_id_left R
  comp_id := compQ_id_right R
  assoc := compQ_assoc R

noncomputable instance preadditive : Preadditive (Object R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom R X.word Y.word))
  add_comp _ _ _ f g h := congrArg (fun L => DFunLike.coe L h) ((compQ R).map_add f g)
  comp_add _ _ _ f g h := (compQ R f).map_add g h

noncomputable instance linear : CategoryTheory.Linear k (Object R) where
  homModule X Y := inferInstanceAs (Module k (Hom R X.word Y.word))
  smul_comp _ _ _ c f g := congrArg (fun L => DFunLike.coe L g) ((compQ R).map_smul c f)
  comp_smul _ _ _ f c g := (compQ R f).map_smul c g

/-- Fully faithful inclusion by nonempty representatives. -/
noncomputable def toPositive : Object R ⥤ Diagram.Object R where
  obj X := ⟨rep X.word⟩
  map f := f

instance : (toPositive R).Full := ⟨Function.surjective_id⟩
instance : (toPositive R).Faithful := ⟨fun h => h⟩

end Diagrams
end ErasedWord
end TYSemigroups.Diagram
