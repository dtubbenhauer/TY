import TYSemigroups.PivotalDimensionFusion
import TYSemigroups.LocalPivotalClassification
import Mathlib.LinearAlgebra.Trace

/-! Proposition 7E.7. The rotation first turns the left output down with its
evaluation. It then uses the cup of the dual and the inverse pivotal map to
return that strand at the right. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Bend the first output around the evaluation of the displayed exact pair. -/
def firstOutput {X U Y : C} (p : ExactPairing X U) (f : 𝟙_ C ⟶ X ⊗ Y) : U ⟶ Y :=
  (ρ_ U).inv ≫ U ◁ f ≫ (α_ U X Y).inv ≫ p.evaluation' ▷ Y ≫ (λ_ Y).hom

theorem firstOutput_injective {X U Y : C} (p : ExactPairing X U) :
    Function.Injective (firstOutput (Y := Y) p) := by
  letI := p
  intro f g h
  apply (tensorLeftHomEquiv (𝟙_ C) X U Y).symm.injective
  apply (cancel_epi (ρ_ U).inv).mp
  exact h

theorem firstOutput_cup_whisker {X U Y : C} (p : ExactPairing X U) (g : U ⟶ Y) :
    firstOutput p (p.coevaluation' ≫ X ◁ g) = g := by
  letI := p
  change (ρ_ U).inv ≫ (tensorLeftHomEquiv (𝟙_ C) X U Y).symm (η_ X U ≫ X ◁ g) = _
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
  simp

@[simp] theorem firstOutput_cup {X U : C} (p : ExactPairing X U) :
    firstOutput p p.coevaluation' = 𝟙 U := by
  simpa using firstOutput_cup_whisker p (𝟙 U)

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

@[simp] theorem firstOutput_smul {X U Y : C} (p : ExactPairing X U) (a : k) (f : 𝟙_ C ⟶ X ⊗ Y) :
    firstOutput p (a • f) = a • firstOutput p f := by simp [firstOutput]

variable {X : C} [HasRightDual X] [HasRightDual (Xᘁ)]

/-- The cyclic rotation of a two-output coupon. Both duals and the rotation
of the returning leg use the chosen rigid structure. -/
def cupRotation (j : X ≅ (Xᘁ)ᘁ) :
    (𝟙_ C ⟶ X ⊗ X) →ₗ[k] (𝟙_ C ⟶ X ⊗ X) where
  toFun f := η_ (Xᘁ) ((Xᘁ)ᘁ) ≫
    firstOutput (HasRightDual.exact (X := X)) f ▷ ((Xᘁ)ᘁ) ≫ X ◁ j.inv
  map_add' f g := by
    simp [firstOutput, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a f := by simp

omit [Preadditive C] [MonoidalPreadditive C] in
private theorem change_cup {V U W : C} (p : ExactPairing V U) (q : ExactPairing V W) :
    p.coevaluation' ≫ V ◁ (rightDualIso p q).hom = q.coevaluation' := by
  simpa using @coevaluation_comp_rightAdjointMate C _ _ V V {rightDual := W, exact := q}
    {rightDual := U, exact := p} (𝟙 V)

/-- In self-dual coordinates the unscaled turn fixes the cup. The two
changes of dual cancel after the first strand has been turned. -/
theorem cupRotation_pair (p : ExactPairing X X) :
    cupRotation (k := k) (PivotalTrace.pairBidual p p) p.coevaluation' = p.coevaluation' := by
  let hX := HasRightDual.exact (X := X)
  let hU := HasRightDual.exact (X := Xᘁ)
  let u := rightDualIso p hX
  let q := @exactPairingCongrLeft C _ _ (Xᘁ) X X p u.symm
  let v := rightDualIso q hU
  have hu : hX.coevaluation' ≫ X ◁ u.inv = p.coevaluation' := change_cup hX p
  have hf : firstOutput hX p.coevaluation' = u.inv := by
    rw [← hu, firstOutput_cup_whisker]
  change hU.coevaluation' ≫ firstOutput hX p.coevaluation' ▷ ((Xᘁ)ᘁ) ≫ X ◁ v.inv = _
  rw [hf, ← change_cup q hU]
  change ((p.coevaluation' ≫ u.hom ▷ X) ≫ (Xᘁ) ◁ v.hom) ≫ u.inv ▷ ((Xᘁ)ᘁ) ≫ X ◁ v.inv = _
  simp only [Category.assoc, whisker_exchange_assoc u.inv v.hom,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]

theorem cupRotation_scaled_pair (z : kˣ) (p : ExactPairing X X) :
    cupRotation (k := k) (PivotalTrace.scaledIso z (PivotalTrace.pairBidual p p)) p.coevaluation' =
    (↑z⁻¹ : k) • p.coevaluation' := by
  dsimp only [cupRotation, LinearMap.coe_mk, AddHom.coe_mk, PivotalTrace.scaledIso]
  rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
  exact congrArg ((↑z⁻¹ : k) • ·) (cupRotation_pair (k := k) p)

end TYSemigroups.Pivotal

namespace TYSemigroups.Diagram.ErasedWord
open Pivotal
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (Object D)
local notation "m" => simpleSum J χ (τ := τ) none
noncomputable local instance cupRotationMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance cupRotationRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance cupRotationPreadd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance cupRotationLin : MonoidalLinear k C := additiveMonoidalLinear J χ H
private noncomputable abbrev redPair :=
  singletonSumPairing J χ H _ _ (redStrandPairing J χ H rfl)

/-- The unit-channel splitting in the local additive diagram category, with
its representative boundary identifications. -/
noncomputable def redUnitCup : 𝟙_ C ⟶ m ⊗ m := (redPair χ (τ := τ)).coevaluation'

variable (j : LocalPivotalStructure χ (τ := τ) hn.out)
local notation "sign" => (localPivotalEquiv χ H j)

/-- (R_2) on the actual diagrams with two red outputs. -/
noncomputable def rotateRedCup : (𝟙_ C ⟶ m ⊗ m) →ₗ[k] (𝟙_ C ⟶ m ⊗ m) :=
  cupRotation (j.val.app m)

theorem rotateRedCup_unitCup :
    rotateRedCup χ j (redUnitCup χ) = ((sign).val : k) • redUnitCup χ := by
  unfold rotateRedCup
  rw [localPivotalEquiv_app]
  change cupRotation (PivotalTrace.scaledIso (sign).val (PivotalTrace.pairBidual
    (redPair χ) (redPair χ))) (redPair χ).coevaluation' = _
  rw [cupRotation_scaled_pair]
  have h : (sign).val⁻¹ = (sign).val :=
    inv_eq_of_mul_eq_one_right (by simpa only [← sq] using (sign).property)
  rw [h]; rfl

/-- Bending identifies every two-red cup with a scalar red endomorphism. -/
theorem redUnitCup_spans (f : 𝟙_ C ⟶ m ⊗ m) : ∃ a : k, a • redUnitCup χ = f := by
  let p := redPair χ (τ := τ)
  obtain ⟨a,ha⟩ := simpleEnd_isScalar χ none (firstOutput p f)
  refine ⟨a,firstOutput_injective p ?_⟩
  change firstOutput p (a • p.coevaluation') = firstOutput p f
  rw [firstOutput_smul, firstOutput_cup, ha]

theorem redUnitCup_finrank : Module.finrank k (𝟙_ C ⟶ m ⊗ m) = 1 := by
  apply finrank_eq_one (redUnitCup χ) _ (redUnitCup_spans χ)
  let p := redPair χ (τ := τ)
  intro h
  have hh := congrArg (firstOutput p) h
  change firstOutput p p.coevaluation' = firstOutput p 0 at hh
  rw [firstOutput_cup] at hh
  have hz : 𝟙 m = 0 := hh.trans (by simp [firstOutput])
  exact one_ne_zero ((simple_scalar_faithful χ (τ := τ) none)
    (a₁ := (1 : k)) (a₂ := 0) (by simpa using hz))

/-- The second indicator is the ordinary linear trace on the cup space. -/
theorem rotateRedCup_trace :
    LinearMap.trace k _ (rotateRedCup χ j) = ((sign).val : k) := by
  have hr := redUnitCup_finrank χ (τ := τ)
  letI : FiniteDimensional k (𝟙_ C ⟶ m ⊗ m) := .of_finrank_eq_succ hr
  have he : rotateRedCup χ j = ((sign).val : k) • LinearMap.id := by
    apply LinearMap.ext
    intro f
    obtain ⟨a,rfl⟩ := redUnitCup_spans χ f
    rw [map_smul, rotateRedCup_unitCup]
    exact smul_comm a ((sign).val : k) (redUnitCup χ (τ := τ))
  rw [he, map_smul, LinearMap.trace_id, hr, Nat.cast_one, smul_eq_mul, mul_one]

end TYSemigroups.Diagram.ErasedWord
