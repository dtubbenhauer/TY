import TYSemigroups.FixedTreeBasis

/-! Faithfulness of the regular path matrices on morphisms between fixed ambient words. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- Equality of the path operators implies equality of every fixed-comb coefficient:
precompose with a splitting comb, postcompose with a fusion comb and read the
single-edge matrix entry at the common root. -/
theorem fixedCoefficients_eq_of_regularEvaluation_eq {U V : Word S} {f g : GlobalHom I χ τ U V}
    (h : regularEvaluation I χ τ hτ U V f = regularEvaluation I χ τ hτ U V g) :
    fixedCoefficients I χ τ hτ U V f = fixedCoefficients I χ τ hτ U V g := by
  funext p
  let J := (fixedComb D).J p.2.1
  let P := (fixedComb D).P p.2.2
  let r := Word.one p.1
  let E := pathInterpretation I χ τ
  let hE : E.Respects D := path_respects I χ τ hτ
  have sandwiched :
      regularEvaluation I χ τ hτ r r (compQ D (compQ D J f) P) =
      regularEvaluation I χ τ hτ r r (compQ D (compQ D J g) P) := by
    have peel (u : GlobalHom I χ τ U V) :
        regularEvaluation I χ τ hτ r r (compQ D (compQ D J u) P) =
        E.stack (E.stack (E.descend hE r U J) (E.descend hE U V u)) (E.descend hE V r P) := by
      exact (E.descend_comp hE (compQ D J u) P).trans
        (congrArg (fun M => E.stack M (E.descend hE V r P)) (E.descend_comp hE J u))
    rw [peel f, peel g]
    exact congrArg (fun M => E.stack (E.stack (E.descend hE r U J) M) (E.descend hE V r P)) h
  exact congrArg (fun M => M (localLabel I p.1) (some 1)
    (unitSpectatorEdge _) (unitSpectatorEdge _)) sandwiched

/-- On each presented Hom-space of nonempty words the regular path representation
is faithful, even when distinct ambient black labels retract to the same label. -/
theorem regularEvaluation_injective (U V : Word S) :
    Function.Injective (regularEvaluation I χ τ hτ U V) := by
  intro f g h
  apply (fixedTreeEvaluation_bijective I χ τ hτ U V).injective
  exact congrArg (TreeBasis.blockCoordinates k ((fixedComb D).Index U) ((fixedComb D).Index V)).symm
    (fixedCoefficients_eq_of_regularEvaluation_eq I χ τ hτ h)

end TYSemigroups.Diagram
