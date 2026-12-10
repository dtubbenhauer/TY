import TYSemigroups.BalanceRestrictionWeights
import TYSemigroups.DrinfeldReducedChannels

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
noncomputable local instance drinfeldPivotMonoidal : MonoidalCategory C := ErasedWord.additiveMonoidalCategory J χ H
noncomputable local instance drinfeldPivotRigid : RigidCategory C := ErasedWord.groupIdealAdditiveRigid χ H

/-- Applying the balancing and then the Drinfeld map agrees with the §7D
pivot as a natural transformation on every finite sum of local words. -/
theorem twist_then_drinfeld_eq_pivot
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
    (θ : Semigroupal.Balance c) :
    (restrictBalance I χ (commutative_of_braiding I χ H c) c θ).val.hom ≫
        Pivotal.drinfeldNat (localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c) =
      ((ErasedWord.localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)).val.hom := by
  apply Pivotal.Resolution.nat_ext (ErasedWord.simpleResolution χ H)
  intro x
  change (restrictBalance I χ _ c θ).val.hom.app (B x) ≫ Pivotal.drinfeldComponent _ (B x) =
    ((((ErasedWord.localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)).val).app (B x)).hom
  rw [restrictBalance_simple, Drinfeld.component_on_strand, ErasedWord.localPivotalEquiv_app,
    Equiv.apply_symm_apply]
  simp only [PivotalTrace.scaledIso, Linear.smul_comp, Category.id_comp, smul_smul]
  congr 1
  cases x with
  | none =>
    change (((diagramBalanceEquiv I χ H c θ).val / (parametersOfDiagram I χ H c).β : kˣ) : k) *
      ((parametersOfDiagram I χ H c).β : k) = ((diagramBalanceEquiv I χ H c θ).val : k)
    rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ (parametersOfDiagram I χ H c).β.ne_zero]
  | some a =>
    change χ.value (I.retraction (I.incl a)) (I.retraction (I.incl a)) * χ.value a a = 1
    rw [I.retraction_incl, ← χ.value_mul_left, exponent_two_of_braiding I χ H c a,
      χ.value_one_left]

/-- The Drinfeld map of the restricted braiding is an isomorphism on every
object. Its inverse can be obtained from the existing §7D pivot and twist. -/
noncomputable def localDrinfeldIso
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding) :
    𝟭 C ≅ Pivotal.doubleDual C :=
  let θ := (diagramBalanceEquiv I χ H c).symm (Pivotal.plusSign k)
  (restrictBalance I χ (commutative_of_braiding I χ H c) c θ).val.symm ≪≫
    ((ErasedWord.localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)).val

theorem localDrinfeldIso_hom
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding) :
    (localDrinfeldIso I χ c).hom =
      Pivotal.drinfeldNat (localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c) := by
  let θ := (diagramBalanceEquiv I χ H c).symm (Pivotal.plusSign k)
  change (restrictBalance I χ (commutative_of_braiding I χ H c) c θ).val.inv ≫
    ((ErasedWord.localPivotalEquiv χ H).symm (diagramBalanceEquiv I χ H c θ)).val.hom = _
  rw [← twist_then_drinfeld_eq_pivot I χ c θ, Iso.inv_hom_id_assoc]

end TYSemigroups.Diagram.Braiding
