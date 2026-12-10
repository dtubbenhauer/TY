import TYSemigroups.Diagram
import TYSemigroups.LocalFourier

/-!
# The global fusion relations (5B.2)–(5B.5)

The eight constructors below impose the relations on parallel linear
combinations of typed trivalent diagrams. Boundary strands always carry
the original semigroup labels. The retraction is applied only to the local
coefficients and to the intermediate red-red channels.
-/

namespace TYSemigroups.Diagram

variable {A S : Type*} [CommGroup A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

private theorem black_black (s t : S) (o : Option S) :
    o ∈ outputs I (some s) (some t) ↔ o = some (s * t) := by
  classical
  simp [outputs, FusionRules.simple]

private theorem black_red (s : S) : none ∈ outputs I (some s) none := by
  classical
  simp [outputs, FusionRules.simple]

private theorem red_black (s : S) : none ∈ outputs I none (some s) := by
  classical
  simp [outputs, FusionRules.simple]

private theorem red_red (a : A) : some (I.incl a) ∈ outputs I none none := by
  classical
  simp [outputs, FusionRules.simple]

omit [Fintype A] in
private theorem outer_left (s : S) (a : A) :
    s * I.incl ((I.retraction s)⁻¹ * a) = I.incl a := by
  rw [← I.incl_retraction_mul, mul_inv_cancel_left]

omit [Fintype A] in
private theorem outer_right (a : A) (s : S) :
    I.incl (a * (I.retraction s)⁻¹) * s = I.incl a := by
  rw [← I.incl_mul_retraction, inv_mul_cancel_right]

local macro "channel" : tactic =>
  `(tactic| simp only [black_black, black_red, red_black, red_red, mul_assoc,
    outer_left, outer_right, Option.some.injEq])

/-- Fuse the first two leaves, through channel e, before fusing to t. -/
def leftFusion (x y z e t : Option S)
    (h₁ : e ∈ outputs I x y := by channel) (h₂ : t ∈ outputs I e z := by channel) :
    Raw I ((Word.one x).append ((Word.one y).append (Word.one z))) (Word.one t) :=
  ((Raw.proj x y ⟨e, h₁⟩).tensor (Raw.id (Word.one z))).comp (Raw.proj e z ⟨t, h₂⟩)

/-- Fuse the last two leaves, through channel f, before fusing to t. -/
def rightFusion (x y z f t : Option S)
    (h₁ : f ∈ outputs I y z := by channel) (h₂ : t ∈ outputs I x f := by channel) :
    Raw I ((Word.one x).append ((Word.one y).append (Word.one z))) (Word.one t) :=
  ((Raw.id (Word.one x)).tensor (Raw.proj y z ⟨f, h₁⟩)).comp (Raw.proj x f ⟨t, h₂⟩)

variable {k : Type*} [Field k] (χ : TYBicharacter A k) (τ : k)

/-- The extra equations in Definition 5B.6, in the fusion convention.
The first four are (5B.2), the next three are (5B.3)–(5B.4), and the
last one is (5B.5). -/
inductive Recoupling : {U V : Word S} → Linear (I := I) k U V → Linear (I := I) k U V → Prop where
  | bbb (s t u : S) : Recoupling
      (atom k (leftFusion I (some s) (some t) (some u) (some (s*t)) (some ((s*t)*u))))
      (atom k (rightFusion I (some s) (some t) (some u) (some (t*u)) (some ((s*t)*u))))
  | bbm (s t : S) : Recoupling
      (atom k (leftFusion I (some s) (some t) none (some (s*t)) none))
      (atom k (rightFusion I (some s) (some t) none none none))
  | bmb (s t : S) : Recoupling
      (atom k (leftFusion I (some s) none (some t) none none))
      ((χ.value (I.retraction s) (I.retraction t))⁻¹ •
        atom k (rightFusion I (some s) none (some t) none none))
  | mbb (s t : S) : Recoupling
      (atom k (leftFusion I none (some s) (some t) none none))
      (atom k (rightFusion I none (some s) (some t) (some (s*t)) none))
  | bmm (s : S) (x : A) : Recoupling
      (atom k (leftFusion I (some s) none none none (some (I.incl x))))
      (atom k (rightFusion I (some s) none none
        (some (I.incl ((I.retraction s)⁻¹ * x))) (some (I.incl x))))
  | mbm (s : S) (x : A) : Recoupling
      (atom k (leftFusion I none (some s) none none (some (I.incl x))))
      ((χ.value (I.retraction s) x)⁻¹ •
        atom k (rightFusion I none (some s) none none (some (I.incl x))))
  | mmb (s : S) (x : A) : Recoupling
      (atom k (leftFusion I none none (some s)
        (some (I.incl (x * (I.retraction s)⁻¹))) (some (I.incl x))))
      (atom k (rightFusion I none none (some s) none (some (I.incl x))))
  | mmm (a : A) : Recoupling
      (atom k (leftFusion I none none none (some (I.incl a)) none))
      (∑ b : A, χ.inverseFourier τ a b •
        atom k (rightFusion I none none none (some (I.incl b)) none))

/-- The nonempty-word presentation with all eight recoupling equations. -/
abbrev globalRelations : Relations I k := fun _ _ f g => Recoupling I χ τ f g

/-- Hom spaces of the specified quotient of typed diagrams. For the TY
calculus take τ satisfying |A|τ² = 1. The presentation itself can be
formed for any τ. -/
abbrev GlobalHom (U V : Word S) := Hom (globalRelations I χ τ) U V

/-- Each imposed fusion equation is an equality of morphisms in the quotient. -/
theorem recoupling_eq {U V : Word S} {f g : Linear (I := I) k U V}
    (h : Recoupling I χ τ f g) :
    (Submodule.Quotient.mk f : GlobalHom I χ τ U V) = Submodule.Quotient.mk g :=
  law_eq (globalRelations I χ τ) (.extra h)

end TYSemigroups.Diagram
