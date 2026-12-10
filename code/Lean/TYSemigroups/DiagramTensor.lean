import TYSemigroups.DiagramCategory
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Strict tensor laws and typed planar diagram contexts

A typed planar context has a single hole. Its action on quotient morphisms is
linear, even when its other branches are arbitrary morphisms. In particular a
red-red-red reassociation may be made after grafting three nonempty subtrees
and inside any number of enclosing tensor products or compositions.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S}
    {R : Relations I k}

inductive Context (R : Relations I k) (U V : Word S) : Word S → Word S → Type _ where
  | hole : Context R U V U V
  | pre {X Y Z} (f : Hom R Z X) (D : Context R U V X Y) : Context R U V Z Y
  | post {X Y Z} (D : Context R U V X Y) (g : Hom R Y Z) : Context R U V X Z
  | left {X Y Z W} (f : Hom R Z W) (D : Context R U V X Y) :
      Context R U V (Z.append X) (W.append Y)
  | right {X Y Z W} (D : Context R U V X Y) (f : Hom R Z W) :
      Context R U V (X.append Z) (Y.append W)

namespace Context

/-- Filling the hole, as a linear map between the two presented Hom-spaces. -/
noncomputable def fill {U V X Y : Word S} :
    Context R U V X Y → Hom R U V →ₗ[k] Hom R X Y
  | .hole => LinearMap.id
  | .pre f D => (compQ R f).comp D.fill
  | .post D g => ((compQ R).flip g).comp D.fill
  | .left f D => (tensorQ R f).comp D.fill
  | .right D g => ((tensorQ R).flip g).comp D.fill

end Context

/-- Assemble a triple of independently chosen subtree projections below a
recoupling site. The outside word keeps its original labels. -/
noncomputable def graftThree {U V W : Word S} {x y z : Option S}
    (f : Hom R U (Word.one x)) (g : Hom R V (Word.one y)) (h : Hom R W (Word.one z)) :
    Hom R (U.append (V.append W)) ((Word.one x).append ((Word.one y).append (Word.one z))) :=
  tensorQ R f (tensorQ R g h)

/-- Cast the endpoints of a quotient map along equalities of words. -/
def castQ {U V U' V' : Word S} (hU : U = U') (hV : V = V') :
    Hom R U V ≃ₗ[k] Hom R U' V' := by
  subst U'
  subst V'
  exact LinearEquiv.refl k _

@[simp] theorem castQ_raw {U V U' V' : Word S} (hU : U = U') (hV : V = V') (f : Raw I U V) :
    castQ hU hV (ofRaw R f) = ofRaw R (f.cast hU hV) := by cases hU; cases hV; rfl

/-- Interchange for arbitrary quotient morphisms follows by fourfold linearity. -/
theorem tensorQ_interchange {U V W U' V' W' : Word S}
    (f : Hom R U V) (g : Hom R V W) (f' : Hom R U' V') (g' : Hom R V' W') :
    tensorQ R (compQ R f g) (compQ R f' g') =
    compQ R (tensorQ R f f') (tensorQ R g g') := by
  induction f using hom_induction R with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single f c =>
    simp only [map_smul, LinearMap.smul_apply]
    apply congrArg (c • ·)
    induction g using hom_induction R with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single g c =>
      simp only [map_smul, LinearMap.smul_apply]
      apply congrArg (c • ·)
      induction f' using hom_induction R with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single f' c =>
        simp only [map_smul, LinearMap.smul_apply]
        apply congrArg (c • ·)
        induction g' using hom_induction R with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | single g' c =>
          simp only [map_smul, LinearMap.smul_apply, tensorQ_ofRaw, compQ_ofRaw]
          exact congrArg (c • ·) (law_eq R (.interchange f g f' g'))

/-- Both bracketings of a triple tensor agree after the strict boundary-word casts. -/
theorem tensorQ_assoc {U V W X Y Z : Word S}
    (f : Hom R U V) (g : Hom R W X) (h : Hom R Y Z) :
    castQ (Word.append_assoc U W Y) (Word.append_assoc V X Z)
      (tensorQ R (tensorQ R f g) h) = tensorQ R f (tensorQ R g h) := by
  induction f using hom_induction R with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single f a =>
    simp only [map_smul, LinearMap.smul_apply]
    apply congrArg (a • ·)
    induction g using hom_induction R with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single g a =>
      simp only [map_smul, LinearMap.smul_apply]
      apply congrArg (a • ·)
      induction h using hom_induction R with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single h a =>
        simp only [map_smul, LinearMap.smul_apply, tensorQ_ofRaw, castQ_raw]
        exact congrArg (a • ·) (law_eq R (.tensor_assoc f g h))

end TYSemigroups.Diagram
