import TYSemigroups.CategoricalChannelTraces
import TYSemigroups.PivotalStrandExtension
import TYSemigroups.PivotalComplexDimension

/-! Closures on the additive diagram category at each of the signs in (7D.2). -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open ThreeRedTrees PivotalTrace PivotalCharacters

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum J χ (τ := τ)
local notation "F" => includeCoupon χ (τ := τ)
noncomputable local instance strandClosureMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance strandClosureRigid : RigidCategory C := groupIdealAdditiveRigid χ H

/-- The sign on the red strand extended to a natural isomorphism on every sum of words. -/
noncomputable def strandPivotIso (ρ : Pivotal.Sign k) : 𝟭 C ≅ Pivotal.doubleDual C :=
  signTwist χ (strandExtension χ H) ρ

@[simp] theorem strandPivotIso_app (ρ : Pivotal.Sign k) (t : Option A) :
    (strandPivotIso χ (τ := τ) ρ).app (B t) = scaledIso (colour ρ.val t) (strandBidual χ H t) := by
  rw [strandPivotIso, signTwist_app, strandExtension_app]

theorem strandPivot_dimensions (ρ : Pivotal.Sign k) (t : Option A) :
    let d := if t.isNone then Pivotal.redDimension ρ τ else 1
    right ((strandPivotIso χ ρ).app (B t)) (𝟙 _) = d • 𝟙 (𝟙_ C) ∧
    left ((strandPivotIso χ ρ).app (B t)) (𝟙 _) = d • 𝟙 (𝟙_ C) := by
  rw [strandPivotIso_app]
  exact signed_strand_dimensions χ ρ t

theorem strandPivot_spherical (ρ : Pivotal.Sign k) {M : C} (f : M ⟶ M) :
    right ((strandPivotIso χ ρ).app M) f = left ((strandPivotIso χ ρ).app M) f :=
  signed_spherical χ (strandExtension χ H) (strandExtension_app χ H) ρ M f

/-- The genuine categorical right trace of the given projector in the additive local category. -/
theorem strandPivot_projector (ρ : Pivotal.Sign k) (a : A) :
    right ((strandPivotIso χ ρ).app ((F).obj (pos D pair))) ((F).map
      (binaryProjector D a : pos D pair ⟶ pos D pair)) = 𝟙 (𝟙_ C) := by
  rw [right_binaryProjector]
  simpa using (strandPivot_dimensions χ (τ := τ) ρ (some a)).1

/-- Diagonal and off-diagonal categorical traces under the inclusion of the
three-red diagram algebra. -/
theorem strandPivot_matrixUnit [DecidableEq A] (ρ : Pivotal.Sign k) (a c : A) :
    right ((strandPivotIso χ ρ).app ((F).obj (pos D triple))) ((F).map
      (matrixUnit J χ (τ := τ) a c : pos D triple ⟶ pos D triple)) =
      if a = c then Pivotal.redDimension ρ τ • 𝟙 (𝟙_ C) else 0 := by
  rw [right_matrixUnit, (strandPivot_dimensions χ (τ := τ) ρ none).1]
  rfl

end TYSemigroups.Diagram.ErasedWord
