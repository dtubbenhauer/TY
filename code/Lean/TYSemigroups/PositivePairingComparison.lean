import TYSemigroups.StrandPairing
import TYSemigroups.PivotalTransport

/-! Under the representative functor the reduced strand caps and cups become
the specified positive strand caps and cups, with the representative
identifications at each of their two endpoints. -/
namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory MonoidalCategory
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "D" => globalRelations I χ τ
local notation "F" => toPositive D
local notation "hτ" => hn.out
noncomputable local instance positivePairingComparisonMonoidalCategory : MonoidalCategory (Diagram.Object D) := positiveMonoidal I χ hτ
noncomputable local instance positivePairingComparisonMonoidalCategory1 : MonoidalCategory (Object D) := monoidal I χ hτ
noncomputable local instance : (F).Monoidal := (representativeCoreMonoidal I χ hτ).toMonoidal

/-- The binary cap square, explicitly in the positive-word category. -/
theorem representative_cap (x y : Option S)
    (P : ExactPairing (pos D (.one x)) (pos D (.one y))) :
    ((eqToHom (congrArg (pos D) (rep_strand y))) ⊗
      (eqToHom (congrArg (pos D) (rep_strand x)))) ≫ P.evaluation' =
      Functor.LaxMonoidal.μ (F) (strandObject I χ y) (strandObject I χ x) ≫
        (F).map (singleStrandPairing I χ hτ x y P).evaluation' ≫ Functor.OplaxMonoidal.η (F) := by
  let i := eqToIso (congrArg (pos D) (rep_strand x))
  let j := eqToIso (congrArg (pos D) (rep_strand y))
  change (j.hom ⊗ i.hom) ≫ P.evaluation' =
    (appendContract D _ _).hom ≫
      (((appendContract D _ _).inv ≫ (j.hom ⊗ i.hom)) ≫ P.evaluation') ≫ 𝟙 _
  simp

/-- The opposite comparison square for the chosen cup. -/
theorem representative_cup (x y : Option S)
    (P : ExactPairing (pos D (.one x)) (pos D (.one y))) :
    P.coevaluation' ≫ ((eqToHom (congrArg (pos D) (rep_strand x).symm)) ⊗
      (eqToHom (congrArg (pos D) (rep_strand y).symm))) =
      Functor.LaxMonoidal.ε (F) ≫ (F).map (singleStrandPairing I χ hτ x y P).coevaluation' ≫
        Functor.OplaxMonoidal.δ (F) (strandObject I χ x) (strandObject I χ y) := by
  let i := eqToIso (congrArg (pos D) (rep_strand x))
  let j := eqToIso (congrArg (pos D) (rep_strand y))
  change P.coevaluation' ≫ (i.inv ⊗ j.inv) =
    𝟙 _ ≫ (P.coevaluation' ≫ ((i.inv ⊗ j.inv) ≫ (appendContract D _ _).hom)) ≫
      (appendContract D _ _).inv
  simp

/-- The exact cap comparison for transporting arbitrary double mates. -/
theorem representative_capOver (x y : Option S)
    (P : ExactPairing (pos D (.one x)) (pos D (.one y))) :
    Pivotal.CapOver (F) (singleStrandPairing I χ hτ x y P) P
      (eqToIso (congrArg (pos D) (rep_strand x))) (eqToIso (congrArg (pos D) (rep_strand y))) :=
  representative_cap I χ x y P

end TYSemigroups.Diagram.ErasedWord
