import TYSemigroups.RedPowerTrace
import TYSemigroups.MarkovPartial
import TYSemigroups.RedSites

/-! A local calculation of (7G.3). The cyclic cut at the red channel
determines the partial closure on two strands. With any word as spectator,
closing through its identity gives the last-site formula. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.RedPowerTrace
open ErasedWord ThreeRedTrees RedSites PivotalTrace
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k] (χ : TYBicharacter A k)
    {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "F" => includeCoupon χ (τ := τ)
local notation "B₀" => simpleSum J χ (τ := τ)
local notation "m" => pos D (red (S := A))
local notation "j" ρ => Equiv.symm (localPivotalEquiv χ H) ρ
noncomputable local instance markovPosMon : MonoidalCategory (Diagram.Object D) := positiveMonoidal J χ H
noncomputable local instance markovSumMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance markovRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance markovMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance markovMonLin : MonoidalLinear k C := additiveMonoidalLinear J χ H
noncomputable local instance markovCouponMonoidal : (F).Monoidal := includeCouponMonoidal χ H

private noncomputable def redIso : (F).obj m ≅ B₀ none :=
  (Mat_.embedding _).mapIso (((positiveEquivalence D).inverse.mapIso
    (eqToIso (congrArg (pos D) (rep_strand (none : Option A)).symm))) ≪≫
    (positiveEquivalence D).unitIso.symm.app _)

/-- The scalar of the full closure is one on each binary projector. -/
theorem localScalar_binary (ρ : Pivotal.Sign k) (b : A) :
    localScalar χ (τ := τ) ρ pair (binary D b) = 1 := by
  change unitScalar χ (right _ ((F).map (binaryProjector D b : pos D pair ⟶ pos D pair))) = 1
  rw [pivotalTrace_binaryProjector, unitScalar_id]

private theorem couponPartial (ρ : Pivotal.Sign k) (b : A) :
    let p : m ⊗ m ⟶ m ⊗ m := binaryProjector D b
    rightPartial ((j ρ).val.app ((F).obj m)) (μ (F) m m ≫ (F).map p ≫ δ (F) m m) =
      (Pivotal.redDimension ρ τ)⁻¹ • 𝟙 ((F).obj m) := by
  let X := (F).obj m
  let p : m ⊗ m ⟶ m ⊗ m := binaryProjector D b
  let w := μ (F) m m ≫ (F).map p ≫ δ (F) m m
  let v := rightPartial ((j ρ).val.app X) w
  let e := redIso χ (τ := τ)
  obtain ⟨z,hz⟩ := simpleEnd_isScalar χ none (e.inv ≫ v ≫ e.hom)
  have hz' : v = z • 𝟙 X := by
    have eq := congrArg (fun f => e.hom ≫ f ≫ e.inv) hz
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp, Linear.comp_smul, Linear.smul_comp] using eq
  change v = _
  rw [hz']
  congr 1
  have hd : right ((j ρ).val.app X) (𝟙 X) = Pivotal.redDimension ρ τ • 𝟙 (𝟙_ C) := by
    have rt := right_conjugate (j ρ) e (𝟙 (B₀ none))
    simpa using rt.trans ((localPivotal_dimensions χ H (j ρ) none).1)
  have hv : right ((j ρ).val.app X) v = 𝟙 (𝟙_ C) := by
    exact (right_rightPartial (j ρ) w).trans
      ((right_conjugate (j ρ) (μIso (F) m m) ((F).map p)).trans
        (pivotalTrace_binaryProjector χ (j ρ) b))
  rw [hz'] at hv
  change rightLinear (R := k) ((j ρ).val.app X) (z • 𝟙 X) = _ at hv
  rw [map_smul] at hv
  change z • right ((j ρ).val.app X) (𝟙 X) = _ at hv
  rw [hd, smul_smul] at hv
  exact eq_inv_of_mul_eq_one_left (unit_scalar_faithful χ (τ := τ) (hv.trans (one_smul k _).symm))

omit hn in
private theorem castEnd_conjugate {U V : Word A} (h : U = V) (f : EndWord D U) :
    castEnd D h f = (eqToHom (congrArg (pos D) h.symm) ≫ f ≫ eqToHom (congrArg (pos D) h)) := by
  cases h
  simp [castEnd]

private theorem append_last (ρ : Pivotal.Sign k) (U : Word A) (f : EndWord D (U.append red)) (b : A) :
    localScalar χ ρ ((U.append red).append red) (tensorRight D _ red f *
      castEnd D (Word.append_assoc U red red).symm (tensorLeft D U pair (binary D b))) =
        (Pivotal.redDimension ρ τ)⁻¹ * localScalar χ ρ (U.append red) f := by
  let X := pos D U
  let p : m ⊗ m ⟶ m ⊗ m := binary D b
  have h := right_map_last (j ρ) (F) (X := X) (M := m) f p _ (couponPartial χ ρ b)
  have ha : castEnd D (Word.append_assoc U red red).symm (tensorLeft D U pair (binary D b)) =
      (α_ X m m).hom ≫ X ◁ p ≫ (α_ X m m).inv := by
    rw [castEnd_conjugate]; rfl
  change unitScalar χ (right _ ((F).map
    ((castEnd D _ (tensorLeft D U pair (binary D b)) : (X ⊗ m) ⊗ m ⟶ (X ⊗ m) ⊗ m) ≫ f ▷ m))) = _
  let close (g : (X ⊗ m) ⊗ m ⟶ (X ⊗ m) ⊗ m) :=
    right ((j ρ).val.app ((F).obj ((X ⊗ m) ⊗ m))) ((F).map (g ≫ f ▷ m))
  refine (congrArg (unitScalar χ) ((congrArg close ha).trans h)).trans ?_
  rw [map_smul]
  rfl

private theorem append_last_cast (ρ : Pivotal.Sign k) (U X W : Word A)
    (hx : U.append red = X) (hw : X.append red = W) (hw' : U.append pair = W)
    (f : EndWord D X) (b : A) :
    localScalar χ ρ W (castEnd D hw (tensorRight D X red f) *
      castEnd D hw' (tensorLeft D U pair (binary D b))) =
      (Pivotal.redDimension ρ τ)⁻¹ * localScalar χ ρ X f := by
  cases hx; cases hw
  exact append_last χ ρ U f b

/-- Close the very last channel while leaving an arbitrary earlier coupon.
This is an equality of unnormalized categorical closure scalars. -/
theorem localScalar_last (ρ : Pivotal.Sign k) (d : ℕ) (f : B D d) (b : A) :
    localScalar χ ρ (word (d+1)) (extend D d f * e D (d+1) (Fin.last (d+1)) b) =
      (Pivotal.redDimension ρ τ)⁻¹ * localScalar χ ρ (word d) f := by
  rw [e_last]
  exact append_last_cast χ ρ (Word.redPower (d+1) (by omega)) (word d) (word (d+1))
    (append_redPower (by omega) (by decide : 0 < 1)) (extendWord d) (atEndWord d) f b

end TYSemigroups.Diagram.RedPowerTrace
