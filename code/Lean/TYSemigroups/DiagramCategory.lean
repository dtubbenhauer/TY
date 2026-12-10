import TYSemigroups.Diagram
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The linear category of nonempty words

The defining category laws in the presentation are relations on raw diagrams.
They extend to all morphisms by bilinearity and passage to the quotient.
Wrapping the word keeps the particular coefficient field, ideal and relation
family in the type used for the mathlib category instance.
-/

namespace TYSemigroups.Diagram

universe u v w

variable {A : Type v} {S : Type u} [Group A] [Semigroup S] [Fintype A]
    {I : GroupIdeal A S} {k : Type w} [Field k] (R : Relations I k)

/-- Induct over a linear combination of diagram classes. -/
@[elab_as_elim] theorem hom_induction {U V : Word S} {p : Hom R U V → Prop}
    (x : Hom R U V) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b))
    (single : ∀ (f : Raw I U V) (c : k), p (c • ofRaw R f)) : p x := by
  let q := (relationSpace R U V).mkQ
  refine Submodule.Quotient.induction_on (relationSpace R U V) x (fun t => ?_)
  change p (q t)
  induction t using Finsupp.induction_linear with
  | zero => simpa using zero
  | add a b ha hb => simpa using add _ _ ha hb
  | single f c =>
    have h : Finsupp.single f c = c • atom k f := by simp [atom, Finsupp.smul_single]
    rw [h, map_smul]
    exact single f c

@[simp] theorem compQ_id_left {U V : Word S} (f : Hom R U V) :
    compQ R (ofRaw R (Raw.id U)) f = f := by
  induction f using hom_induction R with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    simp only [map_smul, compQ_ofRaw]
    exact congrArg (c • ·) (law_eq R (.id_comp f))

@[simp] theorem compQ_id_right {U V : Word S} (f : Hom R U V) :
    compQ R f (ofRaw R (Raw.id V)) = f := by
  induction f using hom_induction R with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f c =>
    simp only [map_smul, LinearMap.smul_apply, compQ_ofRaw]
    exact congrArg (c • ·) (law_eq R (.comp_id f))

theorem compQ_assoc {U V W X : Word S} (f : Hom R U V) (g : Hom R V W) (h : Hom R W X) :
    compQ R (compQ R f g) h = compQ R f (compQ R g h) := by
  induction f using hom_induction R with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single f a =>
    simp only [map_smul, LinearMap.smul_apply]
    apply congrArg (a • ·)
    induction g using hom_induction R with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g b =>
      simp only [map_smul, LinearMap.smul_apply]
      apply congrArg (b • ·)
      induction h using hom_induction R with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single h c =>
        simp only [map_smul, compQ_ofRaw]
        exact congrArg (c • ·) (law_eq R (.comp_assoc f g h))

/-- Objects of the category at these fixed presentation parameters. -/
structure Object (R : Relations I k) where
  word : Word S

open CategoryTheory

noncomputable instance category : Category (Object R) where
  Hom U V := Hom R U.word V.word
  id U := ofRaw R (Raw.id U.word)
  comp f g := compQ R f g
  id_comp := compQ_id_left R
  comp_id := compQ_id_right R
  assoc := compQ_assoc R

noncomputable instance preadditive : Preadditive (Object R) where
  homGroup U V := inferInstanceAs (AddCommGroup (Hom R U.word V.word))
  add_comp U V W f g h := congrArg
    (fun L : Hom R V.word W.word →ₗ[k] Hom R U.word W.word => L h) ((compQ R).map_add f g)
  comp_add _ _ _ f g h := (compQ R f).map_add g h

noncomputable instance linear : CategoryTheory.Linear k (Object R) where
  homModule U V := inferInstanceAs (Module k (Hom R U.word V.word))
  smul_comp U V W c f g := congrArg
    (fun L : Hom R V.word W.word →ₗ[k] Hom R U.word W.word => L g) ((compQ R).map_smul c f)
  comp_smul _ _ _ f c g := (compQ R f).map_smul c g

end TYSemigroups.Diagram
