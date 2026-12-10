import TYSemigroups.RedPowerClosure
import TYSemigroups.RedCellUnits

/-! # Closing arbitrary tree matrix units (§7F)

On a red power all exterior labels lie in the rigid local category. Cyclicity
moves the top tree to the bottom, where orthogonality evaluates the middle.
The complete closure is a morphism at the surviving local ideal unit. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.RedPowerTrace
open ErasedWord IdealRelabelling RedSites
open scoped Classical
noncomputable section
universe u v
variable {A : Type u} {S : Type v} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
    [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hτ.out
local notation "D" => globalRelations I χ τ
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "F" => includeCoupon χ (τ := τ)
local notation "j" ρ => Equiv.symm (localPivotalEquiv χ H) ρ
local instance : MonoidalCategory C := additiveMonoidalCategory J χ H
local instance : RigidCategory C := groupIdealAdditiveRigid χ H

/-- The scalar of the actual pivotal closure of the identity on a black label. -/
theorem localScalar_one_black (ρ : Pivotal.Sign k) (a : A) :
    localScalar χ ρ (τ := τ) (.one (some a)) 1 = 1 := by
  let B := simpleSum J χ (τ := τ) (some a)
  let X := (F).obj (pos D₀ (.one (some a)))
  let e : X ≅ B :=
    (Mat_.embedding _).mapIso (((positiveEquivalence D₀).inverse.mapIso
      (eqToIso (congrArg (pos D₀) (rep_strand (some a)).symm))) ≪≫ (positiveEquivalence D₀).unitIso.symm.app _)
  have h := (localPivotal_dimensions χ H (j ρ) (some a)).1
  have hdim := PivotalTrace.right_cyclic ((j ρ).val.app X) ((j ρ).val.app B) e.hom e.inv
    ((j ρ).val.hom.naturality e.hom)
  change unitScalar χ (PivotalTrace.right _ ((F).map (𝟙 _))) = _
  rw [(F).map_id, ← e.hom_inv_id, hdim, e.inv_hom_id]
  change PivotalTrace.right _ (𝟙 B) = _ at h
  rw [h]
  simp

/-- Cyclicity of the retracted local trace for rectangular diagrams. -/
theorem scalar_cyclic (ρ : Pivotal.Sign k) {U V : Word S}
    (f : Diagram.Hom D U V) (g : Diagram.Hom D V U) :
    scalar I χ ρ U (compQ D f g) = scalar I χ ρ V (compQ D g f) := by
  let G := (retractIdeal I).functor χ τ H
  let X : Diagram.Object D := ⟨U⟩
  let Y : Diagram.Object D := ⟨V⟩
  change localScalar χ ρ _ (G.map ((f : X ⟶ Y) ≫ g)) =
    localScalar χ ρ _ (G.map ((g : Y ⟶ X) ≫ f))
  rw [G.map_comp, G.map_comp]
  exact localScalar_cyclic χ ρ _ _

theorem scalar_one_strand (ρ : Pivotal.Sign k) (t : Option S) :
    scalar I χ ρ (τ := τ) (.one t) 1 = if t.isNone then Pivotal.redDimension ρ τ else 1 := by
  let G := (retractIdeal I).functor χ τ H
  let X : Diagram.Object D := ⟨Word.one t⟩
  change localScalar χ ρ _ (G.map (𝟙 X)) = _
  rw [G.map_id]
  cases t with
  | none => exact localScalar_one_red χ ρ
  | some s => exact localScalar_one_black χ ρ (I.retraction s)

variable [Fintype S]
/-- A diagonal diagram closes to its root dimension, an off-diagonal one to zero.
For arbitrary words the scalar is taken after retraction to the local category. -/
theorem scalar_matrixUnit (ρ : Pivotal.Sign k) (W : Word S) (t : Option S)
    (a b : (fixedComb D).Index W t) :
    scalar I χ ρ W (RedCells.matrixUnit I χ τ W t a b) =
      if a = b then (if t.isNone then Pivotal.redDimension ρ τ else 1) else 0 := by
  let B := fixedComb D
  change scalar I χ ρ W (compQ D (B.P b) (B.J a)) = _
  rw [scalar_cyclic]
  by_cases h : a = b
  · subst b
    rw [B.cancel, if_pos rfl]
    exact scalar_one_strand I χ ρ t
  · rw [B.off a b h, map_zero, if_neg h]

end

section
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "D" => globalRelations I χ τ

/-- The categorical closure of the actual tree matrix unit at every positive
red power. The boundary on the right is the local ideal unit. -/
theorem ambientClosure_matrixUnit (ρ : Pivotal.Sign k) (n : ℕ) (hn : 0 < n) (t : Option S)
    (a b : (fixedComb D).Index (Word.redPower n hn) t) :
    ambientClosure I χ ρ n hn (RedCells.matrixUnit I χ τ _ t a b) =
      (if a = b then (if t.isNone then Pivotal.redDimension ρ τ else 1) else 0) •
        𝟙 (closureBoundary I χ (τ := τ)) := by
  rw [ambientClosure_eq_scalar, scalar_matrixUnit]

end
end TYSemigroups.Diagram.RedPowerTrace
