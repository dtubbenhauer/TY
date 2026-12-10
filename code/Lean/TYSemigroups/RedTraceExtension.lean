import TYSemigroups.RedTraceRelabelling
import TYSemigroups.MarkovPartial

/-! Appending a straight red strand multiplies the categorical scalar trace by
the red dimension. Normalization removes this factor in the positive red tower. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem right_whisker_dimension (j : Pivotal.Structure C) {Y : C} (c : k)
    (hY : right (j.val.app Y) (𝟙 Y) = c • 𝟙 _) {X : C} (f : X ⟶ X) :
    right (j.val.app (X ⊗ Y)) (f ▷ Y) = c • right (j.val.app X) f := by
  rw [← right_rightPartial, rightPartial]
  erw [partial_whisker (η_ Y (Yᘁ)) ((j.val.app Y).hom ▷ Yᘁ ≫ ε_ (Yᘁ) ((Yᘁ)ᘁ)) f]
  change η_ Y (Yᘁ) ≫ (𝟙 Y ≫ (j.val.app Y).hom) ▷ Yᘁ ≫ ε_ (Yᘁ) ((Yᘁ)ᘁ) = _ at hY
  rw [Category.id_comp] at hY
  rw [hY]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.comp_smul,
    Linear.smul_comp, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact map_smul (rightLinear (R := k) (j.val.app X)) _ _

end TYSemigroups.PivotalTrace
namespace TYSemigroups.Diagram.RedPowerTrace
open ErasedWord IdealRelabelling RedSites PivotalTrace
open Functor.Monoidal Functor.OplaxMonoidal Functor.LaxMonoidal
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S]
    [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hτ.out
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "F" => includeCoupon χ (τ := τ)
local notation "j" ρ => Equiv.symm (localPivotalEquiv χ H) ρ
noncomputable local instance extTrMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance extTrRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance extTrMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance extTrMonLin : MonoidalLinear k C := additiveMonoidalLinear J χ H

theorem localScalar_tensorRight (ρ : Pivotal.Sign k) (U V : Word A) (f : EndWord D₀ U) :
    localScalar χ ρ _ (tensorRight D₀ U V f) =
      localScalar χ ρ (τ := τ) V 1 * localScalar χ ρ U f := by
  letI := positiveMonoidal J χ H
  letI := includeCouponMonoidal χ H
  let X := pos D₀ U
  let Y := pos D₀ V
  have hY := localScalar_spec χ ρ (τ := τ) V 1
  change right _ ((F).map (𝟙 Y)) = _ at hY
  rw [(F).map_id] at hY
  let c := localScalar χ ρ (τ := τ) V 1
  have hc := right_whisker_dimension (j ρ) c hY ((F).map (f : X ⟶ X))
  have hi := right_conjugate (j ρ) (μIso (F) X Y).symm ((F).map (f : X ⟶ X) ▷ (F).obj Y)
  have hw : right ((j ρ).val.app ((F).obj (X ⊗ Y))) ((F).map (f ▷ Y)) =
      c • right ((j ρ).val.app ((F).obj X)) ((F).map f) := by
    rw [map_whiskerRight]
    exact hi.trans hc
  exact (congrArg (unitScalar χ) hw).trans (by simp only [map_smul, smul_eq_mul]; rfl)

theorem localScalar_extend (ρ : Pivotal.Sign k) (d : ℕ) (f : RedSites.B D₀ d) :
    localScalar χ ρ _ (extend D₀ d f) =
      Pivotal.redDimension ρ τ * localScalar χ ρ _ f := by
  change localScalar χ ρ _ (castEnd D₀ _ (tensorRight D₀ _ _ f)) = _
  rw [localScalar_cast, localScalar_tensorRight, localScalar_one_red]

omit [Fintype S] in
theorem normalized_extend (ρ : Pivotal.Sign k) (d : ℕ) (f : RedSites.B D d) :
    normalized I χ ρ (d+3) (by omega) (extend D d f) =
      normalized I χ ρ (d+2) (by omega) f := by
  rw [normalized_apply, normalized_apply, scalar_redRelabel, scalar_redRelabel,
    redRelabel_extend, localScalar_extend, pow_succ]
  have ht : τ ≠ 0 := by intro z; have := H; simp [z] at this
  have hd : Pivotal.redDimension ρ τ ≠ 0 := mul_ne_zero ρ.val.ne_zero (inv_ne_zero ht)
  field_simp
  ring

end TYSemigroups.Diagram.RedPowerTrace
