import TYSemigroups.DrinfeldPivot
import TYSemigroups.CategoricalRedCurl

/-! Compose the restricted balancing with the actual Drinfeld map on all
finite sums. Its value is the already classified pivotal structure of §7D. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Braiding

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object (globalRelations J χ τ))
local notation "B" => ErasedWord.simpleSum J χ (τ := τ)
noncomputable local instance balancingPivotMonoidal : MonoidalCategory C := ErasedWord.additiveMonoidalCategory J χ H
noncomputable local instance balancingPivotRigid : RigidCategory C := ErasedWord.groupIdealAdditiveRigid χ H

/-- The right partial trace of the literal local crossing equals the red
component of the given balancing with its induced pivotal structure. -/
theorem positiveCurl_eq_twist (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
    (θ : Semigroupal.Balance c) :
    PivotalTrace.rightPartial
        (((ErasedWord.localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)).val.app (B none))
        (((localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c).braiding (B none) (B none)).hom) =
      (restrictBalance I χ (commutative_of_braiding I χ H c) c θ).val.hom.app (B none) :=
  ErasedWord.pivotalPartial_redCrossing_eq_twist I χ c θ

/-- Equality in the original unreduced ambient diagram quotient, with the
actual balancing read on its singleton red matrix entry. -/
theorem ambientPositiveCurl_eq_twist (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
    (θ : Semigroupal.Balance c) :
    PivotalClosure.partialPair I χ ((diagramBalanceEquiv I χ H c θ).val : k) (redCrossing I χ c) =
      (θ.val.hom.app (balanceStrand I χ (τ := τ) none)) PUnit.unit PUnit.unit := by
  rw [partialPair_redCrossing, balance_red]
  change _ = (((diagramBalanceEquiv I χ H c θ).val : k) / ((parametersOfDiagram I χ H c).β : k)) •
    (𝟙 (balanceStrand I χ (τ := τ) none)) PUnit.unit PUnit.unit
  rw [Mat_.id_apply_self, div_eq_mul_inv]
  rfl

end TYSemigroups.Diagram.Braiding
