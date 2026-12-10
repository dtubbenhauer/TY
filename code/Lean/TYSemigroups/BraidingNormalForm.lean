import TYSemigroups.BraidingVertices

/-! Read the normal form directly from an arbitrary braiding of diagrams. -/
namespace TYSemigroups.Diagram.Braiding
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "D" => globalRelations I χ τ

include H in
theorem commutative_of_braiding (c : (additiveSemigroupal D).Braiding) : ∀ s t : S, s*t=t*s :=
  ((diagramBraiding_nonempty_iff I χ H).mp ⟨c⟩).1

include H in
theorem exponent_two_of_braiding (c : (additiveSemigroupal D).Braiding) : ∀ a : A, a*a=1 :=
  ((diagramBraiding_nonempty_iff I χ H).mp ⟨c⟩).2.1

/-- The red–black crossings on ideal labels determine q, and the identity
channel of the red–red crossing determines β. -/
noncomputable def parametersOfDiagram (H : (Fintype.card A : k) * τ^2=1) (c : (additiveSemigroupal D).Braiding) : χ.BraidingParameters τ :=
  channelParameters I χ H ((treeBasisSemigroupalEquivalence I χ H).braidingEquiv.symm c)

theorem parametersOfDiagram_q (c : (additiveSemigroupal D).Braiding) (a : A) :
    (parametersOfDiagram I χ H c).q a = (diagramCoefficients I χ H c).right (I.incl a) := rfl

theorem parametersOfDiagram_beta (c : (additiveSemigroupal D).Braiding) :
    (parametersOfDiagram I χ H c).β = (diagramCoefficients I χ H c).red 1 := rfl

/-- Equation (8B.6) in the presented Hom-space, for any two generating
labels and any braiding. All coefficients use the ground field of the input diagram. -/
theorem crossing_normal_form (c : (additiveSemigroupal D).Braiding) (x y : Option S) :
    crossingAt I χ c x y =
      ∑ t : outputs I x y, ((normalCoefficients I χ (parametersOfDiagram I χ H c)).value I x y t : k) •
        compQ D (ofRaw D (.proj x y t)) (ofRaw D (.incl y x
          ⟨t,swapAllowed I (commutative_of_braiding I χ H c) t.2⟩)) :=
  (crossing_expansion I χ H c (commutative_of_braiding I χ H c) x y).trans
    (congrArg (fun d : Coefficients A S k => ∑ t : outputs I x y, (d.value I x y t : k) •
      compQ D (ofRaw D (.proj x y t)) (ofRaw D (.incl y x
        ⟨t,swapAllowed I (commutative_of_braiding I χ H c) t.2⟩)))
      (diagram_coefficients I χ H c (commutative_of_braiding I χ H c) (exponent_two_of_braiding I χ H c)))

end TYSemigroups.Diagram.Braiding
