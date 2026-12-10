import TYSemigroups.IdealPivotalTrace
import TYSemigroups.ErasedSimpleModules
import TYSemigroups.SingletonMonoidal
import TYSemigroups.LocalPivotalTests
import TYSemigroups.RedPlacement

/-! Scalar extraction from the categorical local closure, and the normalization
of Proposition 7G.1 on the actual positive red boundary. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram
namespace ErasedWord

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ

/-- Erasure followed by the inclusion into the additive envelope of diagrams. -/
noncomputable def includeCouponMonoidal :
    letI := positiveMonoidal J χ H
    letI := additiveMonoidalCategory J χ H
    (includeCoupon χ (τ := τ)).Monoidal := by
  letI := positiveMonoidal J χ H
  letI := monoidal J χ H
  letI := additiveMonoidalCategory J χ H
  let E := positiveEquivalence D
  letI : E.functor.Monoidal := (representativeCoreMonoidal J χ H).toMonoidal
  letI := E.inverseMonoidal
  letI := singletonMonoidal J χ H
  exact inferInstanceAs ((E.inverse ⋙ Mat_.embedding _).Monoidal)

end ErasedWord
namespace RedPowerTrace
open ErasedWord IdealRelabelling RedSites
universe u v
variable {A : Type u} {S : Type v} {k : Type*} [CommGroup A] [Semigroup S]
    [Fintype A] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hτ.out
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "F" => includeCoupon χ (τ := τ)
local notation "j" ρ => Equiv.symm (localPivotalEquiv χ H) ρ
noncomputable local instance redTrMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance redTrRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance redTrMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance redTrMonLin : MonoidalLinear k C := additiveMonoidalLinear J χ H

private noncomputable def couponLinear : (F).Linear k := by
  let E := positiveEquivalence D₀
  letI : E.functor.Linear k := ⟨fun {_ _} _ _ => rfl⟩
  letI : (Mat_.embedding (ErasedWord.Object D₀)).Linear k := ⟨fun {_ _} _ _ => rfl⟩
  exact inferInstanceAs ((E.inverse ⋙ Mat_.embedding _).Linear k)

private noncomputable def couponAdditive : (F).Additive := by
  let E := positiveEquivalence D₀
  letI : E.functor.Additive := ⟨fun {_ _ _ _} => rfl⟩
  exact inferInstanceAs ((E.inverse ⋙ Mat_.embedding _).Additive)

/-- The unit of the local additive category is the singleton sum on the
empty reduced word. Read its sole matrix entry as an endomorphism of e. -/
noncomputable def unitScalar : End (𝟙_ C) →ₗ[k] k where
  toFun f := emptyEndEquiv J χ H (f PUnit.unit PUnit.unit)
  map_add' _ _ := map_add _ _ _
  map_smul' a _ := map_smul (emptyEndEquiv J χ H).toLinearMap a _

@[simp] theorem unitScalar_id : unitScalar χ (τ := τ) (𝟙 (𝟙_ C)) = 1 := by
  change emptyEndEquiv J χ H ((𝟙 (𝟙_ C)) PUnit.unit PUnit.unit) = _
  rw [Mat_.id_apply_self]
  exact map_one (emptyEndEquiv J χ H)

theorem unitScalar_spec (f : End (𝟙_ C)) : f = unitScalar χ f • 𝟙 _ := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  change f PUnit.unit PUnit.unit = unitScalar χ f • (𝟙 (𝟙_ C)) PUnit.unit PUnit.unit
  rw [Mat_.id_apply_self]
  apply (emptyEndEquiv J χ H).injective
  change _ = emptyEndEquiv J χ H (_ • (1 : emptyEnd J χ))
  rw [map_smul, map_one, smul_eq_mul, mul_one]
  rfl

/-- The unnormalized scalar obtained by closing a local positive-word coupon. -/
noncomputable def localScalar (ρ : Pivotal.Sign k) (U : Word A) :
    EndWord D₀ U →ₗ[k] k := by
  letI := couponAdditive χ (τ := τ)
  letI := couponLinear χ (τ := τ)
  exact (unitScalar χ).comp ((PivotalTrace.rightLinear (R := k) ((j ρ).val.app ((F).obj (pos D₀ U)))).comp
    ((F).mapLinearMap k))

theorem localScalar_spec (ρ : Pivotal.Sign k) (U : Word A) (f : EndWord D₀ U) :
    PivotalTrace.right ((j ρ).val.app ((F).obj (pos D₀ U))) ((F).map f) =
        localScalar χ ρ U f • 𝟙 (𝟙_ C) := unitScalar_spec χ _

theorem localScalar_cast (ρ : Pivotal.Sign k) {U V : Word A} (h : U = V) (f : EndWord D₀ U) :
    localScalar χ ρ V (castEnd D₀ h f) = localScalar χ ρ U f := by cases h; rfl

theorem localScalar_cyclic (ρ : Pivotal.Sign k) {U V : Word A}
    (f : Diagram.Hom D₀ U V) (g : Diagram.Hom D₀ V U) :
    localScalar χ ρ U (compQ D₀ f g) = localScalar χ ρ V (compQ D₀ g f) := by
  let X := pos D₀ U
  let Y := pos D₀ V
  change unitScalar χ (PivotalTrace.right _ ((F).map ((f : X ⟶ Y) ≫ g))) =
    unitScalar χ (PivotalTrace.right _ ((F).map ((g : Y ⟶ X) ≫ f)))
  rw [Functor.map_comp, Functor.map_comp]
  exact congrArg (unitScalar χ) (PivotalTrace.right_cyclic _ _ _ _ ((j ρ).val.hom.naturality ((F).map f)))

/-- Close the local diagram obtained by relabelling with the group-ideal
retraction. On red powers this recovers the coupon in the full local subcategory. -/
noncomputable def scalar (ρ : Pivotal.Sign k) (U : Word S) : EndWord D U →ₗ[k] k :=
  (localScalar χ ρ ((retractIdeal I).word U)).comp ((retractIdeal I).mapHom χ τ H U U)

/-- The normalized categorical trace on n ≥ 1 red strands. -/
noncomputable def normalized (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n) :
    EndWord D (Word.redPower n hn) →ₗ[k] k :=
  ((Pivotal.redDimension ρ τ)^n)⁻¹ • scalar I χ ρ (Word.redPower n hn)

theorem normalized_apply (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n)
    (f : EndWord D (Word.redPower n hn)) :
    normalized I χ ρ n hn f = scalar I χ ρ _ f / (Pivotal.redDimension ρ τ)^n := by
  simp only [normalized, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

omit [Fintype A] in
@[simp] theorem retract_power {n : ℕ} (hn : 0 < n) :
    (retractIdeal I).word (Word.redPower n hn) = (Word.redPower n hn : Word A) := by
  simp [IdealRelabelling.word, Word.redPower, IdealRelabelling.lbl]

set_option maxHeartbeats 1200000 in
theorem normalized_mul_comm (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n)
    (f g : EndWord D (Word.redPower n hn)) :
    normalized I χ ρ n hn (f * g) = normalized I χ ρ n hn (g * f) := by
  rw [normalized_apply, normalized_apply]
  congr 1
  let R := (retractIdeal I).functor χ τ H
  let X : Diagram.Object D := ⟨Word.redPower n hn⟩
  change localScalar χ ρ _ (R.map ((g : X ⟶ X) ≫ f)) = localScalar χ ρ _ (R.map ((f : X ⟶ X) ≫ g))
  rw [Functor.map_comp, Functor.map_comp]
  exact localScalar_cyclic χ ρ _ _

private theorem dimension_iso (ρ : Pivotal.Sign k) {X Y : C} (e : X ≅ Y) :
    PivotalTrace.right ((j ρ).val.app X) (𝟙 X) = PivotalTrace.right ((j ρ).val.app Y) (𝟙 Y) := by
  simpa only [Iso.hom_inv_id, Iso.inv_hom_id] using
    PivotalTrace.right_cyclic ((j ρ).val.app X) ((j ρ).val.app Y) e.hom e.inv
      ((j ρ).val.hom.naturality e.hom)

theorem localScalar_one_red (ρ : Pivotal.Sign k) :
    localScalar χ ρ (τ := τ) (.one none) 1 = Pivotal.redDimension ρ τ := by
  let B := simpleSum J χ (τ := τ) none
  let e : (F).obj (pos D₀ (.one none)) ≅ B :=
    (Mat_.embedding _).mapIso (((positiveEquivalence D₀).inverse.mapIso
      (eqToIso (congrArg (pos D₀) (rep_strand none).symm))) ≪≫ (positiveEquivalence D₀).unitIso.symm.app _)
  have h := (localPivotal_dimensions χ H (j ρ) none).1
  change localScalar χ ρ (.one none) (𝟙 _) = _
  change unitScalar χ (PivotalTrace.right _ ((F).map (𝟙 _))) = _
  rw [(F).map_id, dimension_iso χ ρ e]
  change PivotalTrace.right _ (𝟙 B) = _ at h
  rw [h]
  simp

theorem localScalar_one_append (ρ : Pivotal.Sign k) (U V : Word A) :
    localScalar χ ρ (τ := τ) (U.append V) 1 = localScalar χ ρ (τ := τ) U 1 * localScalar χ ρ (τ := τ) V 1 := by
  letI := positiveMonoidal J χ H
  letI := includeCouponMonoidal χ H
  let X := pos D₀ U
  let Y := pos D₀ V
  have hU := localScalar_spec χ ρ (τ := τ) U 1
  have hV := localScalar_spec χ ρ (τ := τ) V 1
  change PivotalTrace.right _ ((F).map (𝟙 X)) = _ at hU
  change PivotalTrace.right _ ((F).map (𝟙 Y)) = _ at hV
  rw [(F).map_id] at hU hV
  change unitScalar χ (PivotalTrace.right _ ((F).map (𝟙 (X ⊗ Y)))) = _
  rw [(F).map_id]
  have hs := (dimension_iso χ ρ (Functor.Monoidal.μIso (F) X Y).symm).trans
    (PivotalTrace.right_tensor_dimension (j ρ) _ _ _ _ hU hV)
  exact (congrArg (unitScalar χ) hs).trans (by simp)

theorem localScalar_one_power (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n) :
    localScalar χ ρ (τ := τ) (Word.redPower n hn) 1 = (Pivotal.redDimension ρ τ)^n := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [pow_one] using localScalar_one_red χ (τ := τ) ρ
  | succ n hn ih =>
    have h := RedSites.append_redPower (S := A) hn (by decide : 0 < 1)
    rw [← h, localScalar_one_append, ih, pow_succ]
    exact congrArg (_ * ·) (localScalar_one_red χ (τ := τ) ρ)

theorem scalar_one_power (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n) :
    scalar I χ ρ (τ := τ) (Word.redPower n hn) 1 = (Pivotal.redDimension ρ τ)^n := by
  let G := (retractIdeal I).functor χ τ H
  let X : Diagram.Object D := ⟨Word.redPower n hn⟩
  change localScalar χ ρ ((retractIdeal I).word _) (G.map (𝟙 X)) = _
  rw [G.map_id]
  change localScalar χ ρ ((retractIdeal I).word _) 1 = _
  rw [retract_power, localScalar_one_power]

@[simp] theorem normalized_one (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n) :
    normalized I χ ρ (τ := τ) n hn 1 = 1 := by
  have ht : τ ≠ 0 := by intro h; have := H; simp [h] at this
  have hd : Pivotal.redDimension ρ τ ≠ 0 := mul_ne_zero ρ.val.ne_zero (inv_ne_zero ht)
  rw [normalized_apply, scalar_one_power, div_self (pow_ne_zero _ hd)]

end RedPowerTrace
end TYSemigroups.Diagram
