import TYSemigroups.IdealCupRotation
import TYSemigroups.PositivePivotalTrace

/-! # The degree-two Frobenius–Schur endomorphism

Shimizu, *Frobenius–Schur indicators in Tambara–Yamagami categories*,
§2.2, equation (2), uses the two rigid Hom adjunctions A and B followed
by the inverse pivotal component. At degree two there is no reassociation
of tensor powers. We insert the two unit identifications between A and B.
The resulting endomorphism acts on the very same Hom-space as the bend
of Proposition 7E.7. -/

open CategoryTheory MonoidalCategory

namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C] {X : C}
    [HasRightDual X] [HasRightDual (Xᘁ)]

/-- The composite of the two rigid adjunctions in [Shi11, (2)] at n = 2.
The intermediate boundary changes from the dual tensored on the right
with the unit to the unit tensored on the left with the dual. -/
def secondIndicatorTurn (j : X ≅ (Xᘁ)ᘁ) (f : 𝟙_ C ⟶ X ⊗ X) : 𝟙_ C ⟶ X ⊗ X :=
  let a := (tensorLeftHomEquiv (𝟙_ C) X (Xᘁ) X).symm f
  tensorRightHomEquiv (𝟙_ C) (Xᘁ) ((Xᘁ)ᘁ) X
    ((λ_ (Xᘁ)).hom ≫ (ρ_ (Xᘁ)).inv ≫ a) ≫ X ◁ j.inv

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The rigid-adjunction turn is the pivotal diagrammatic bend on every coupon. -/
theorem secondIndicatorTurn_eq_cupRotation (j : X ≅ (Xᘁ)ᘁ) (f : 𝟙_ C ⟶ X ⊗ X) :
    secondIndicatorTurn j f = cupRotation (k := k) j f := by
  let B := tensorRightHomEquiv (𝟙_ C) (Xᘁ) ((Xᘁ)ᘁ) X
  let h := firstOutput (HasRightDual.exact (X := X)) f
  change B ((λ_ (Xᘁ)).hom ≫ h) ≫ X ◁ j.inv =
    η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ h ▷ ((Xᘁ)ᘁ) ≫ X ◁ j.inv
  have hB : B ((λ_ (Xᘁ)).hom ≫ h) = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ h ▷ ((Xᘁ)ᘁ) := by
    apply B.symm.injective
    rw [Equiv.symm_apply_apply]
    exact (tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight h).symm
  rw [hB, Category.assoc]

/-- Shimizu's degree-two operator as a linear map. -/
def secondIndicatorOperator (j : X ≅ (Xᘁ)ᘁ) :
    (𝟙_ C ⟶ X ⊗ X) →ₗ[k] (𝟙_ C ⟶ X ⊗ X) where
  toFun := secondIndicatorTurn j
  map_add' f g := by
    simpa only [secondIndicatorTurn_eq_cupRotation (k := k)] using (cupRotation (k := k) j).map_add f g
  map_smul' a f := by
    simpa only [secondIndicatorTurn_eq_cupRotation (k := k)] using (cupRotation (k := k) j).map_smul a f

/-- Equality of operators before taking their ordinary linear traces. -/
theorem secondIndicatorOperator_eq (j : X ≅ (Xᘁ)ᘁ) :
    secondIndicatorOperator (k := k) j = cupRotation j := by
  ext f
  exact secondIndicatorTurn_eq_cupRotation j f

end TYSemigroups.Pivotal

namespace TYSemigroups.Diagram.ErasedWord

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations J χ τ))
local notation "m" => simpleSum J χ (τ := τ) none
noncomputable local instance secondIndicatorMonoidalCategory : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance secondIndicatorRigidCategory : RigidCategory C := groupIdealAdditiveRigid χ H
local instance secondIndicatorMonoidalPreadditive : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance secondIndicatorMonoidalLinear : MonoidalLinear k C := additiveMonoidalLinear J χ H

/-- Proposition 7E.7 with the indicator written as the trace of the two
rigid Hom adjunctions in [Shi11, §2.2]. -/
theorem secondIndicator_red (j : LocalPivotalStructure χ (τ := τ) H) :
    LinearMap.trace k _ (Pivotal.secondIndicatorOperator (j.val.app m)) =
      ((localPivotalEquiv χ H j).val : k) := by
  rw [Pivotal.secondIndicatorOperator_eq]
  exact rotateRedCup_trace χ j

/-- Transport of Shimizu's degree-two turn into a possibly nonunital ambient
semigroup. Its domain boundary is the ideal identity strand. -/
theorem includeTwoOutput_secondIndicator {S : Type*} [Semigroup S] [Fintype S]
    (I : GroupIdeal A S) (j : LocalPivotalStructure χ (τ := τ) H) (f : 𝟙_ C ⟶ m ⊗ m) :
    includeTwoOutput I χ (Pivotal.secondIndicatorOperator (k := k) (j.val.app m) f) =
      RedDuality.rotateIdealCup I χ (localPivotalEquiv χ H j) (includeTwoOutput I χ f) := by
  rw [Pivotal.secondIndicatorOperator_eq]
  exact includeTwoOutput_rotate I χ j f

section Complex

variable (χ₀ : TYBicharacter A ℂ) {τ₀ : ℂ}
    [h₀ : Fact ((Fintype.card A : ℂ) * τ₀^2 = 1)]
local notation "D₀" => globalRelations (GroupIdeal.whole A) χ₀ τ₀
local notation "C₀" => Mat_ (Object D₀)
local notation "m₀" => simpleSum (GroupIdeal.whole A) χ₀ (τ := τ₀) none
noncomputable local instance secondIndicatorPositiveMonoidalCategory : MonoidalCategory C₀ :=
  additiveMonoidalCategory (GroupIdeal.whole A) χ₀ h₀.out
noncomputable local instance secondIndicatorPositiveRigidCategory : RigidCategory C₀ := groupIdealAdditiveRigid χ₀ h₀.out
local instance secondIndicatorPositiveMonoidalPreadditive : MonoidalPreadditive C₀ := additiveMonoidalPreadditive (GroupIdeal.whole A) χ₀ h₀.out
local instance secondIndicatorPositiveMonoidalLinear : MonoidalLinear ℂ C₀ := additiveMonoidalLinear (GroupIdeal.whole A) χ₀ h₀.out

/-- For the positive pivotal structure the second indicator is the sign
ν = τ√|A|, for both complex choices of τ. -/
theorem secondIndicator_positive_red :
    LinearMap.trace ℂ _ (Pivotal.secondIndicatorOperator
      ((positivePivotal χ₀ (τ := τ₀)).val.app m₀)) =
        τ₀ * (Real.sqrt (Fintype.card A : ℝ) : ℂ) := by
  rw [secondIndicator_red, positivePivotal, Equiv.apply_symm_apply]
  rfl

end Complex
end TYSemigroups.Diagram.ErasedWord
