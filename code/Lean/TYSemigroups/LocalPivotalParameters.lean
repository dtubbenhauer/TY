import TYSemigroups.PivotalStrandTraces
import TYSemigroups.LocalDoubleDual
import TYSemigroups.PivotalTorsor
import TYSemigroups.PivotalCharacterTransport
import TYSemigroups.SphericalReduction

/-! Parametrization relative to a base isomorphism and evaluation of the
two traces in strand coordinates. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open PivotalCharacters PivotalTrace

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "C" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)
noncomputable local instance parameterMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance parameterRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance parameterMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance parameterMonLin : MonoidalLinear k C := additiveMonoidalLinear J χ H

/-- The difference of arbitrary pivots is a monoidal automorphism of the identity. -/
noncomputable def localPivotalEquivOfBase (j₀ : LocalPivotalStructure χ H) :
    LocalPivotalStructure χ H ≃ Pivotal.Sign k :=
  (Pivotal.translate j₀).symm.trans (localCharacterEquiv χ H)

/-- Twisting the base identification on all finite sums. -/
noncomputable def signTwist (j₀ : 𝟭 C ≅ Pivotal.doubleDual C) (ρ : Pivotal.Sign k) :
    𝟭 C ≅ Pivotal.doubleDual C := ((localCharacterEquiv χ H).symm ρ).val ≪≫ j₀

theorem signTwist_app (j₀ : 𝟭 C ≅ Pivotal.doubleDual C) (ρ : Pivotal.Sign k) (t : Option A) :
    (signTwist χ j₀ ρ).app (B t) = scaledIso (colour ρ.val t) (j₀.app (B t)) := by
  apply Iso.ext
  change ((localCharacterEquiv χ H).symm ρ).val.hom.app _ ≫ j₀.hom.app _ = _
  rw [localCharacterEquiv_symm_simple]
  simp [scaledIso, Linear.smul_comp]

theorem localPivotalEquivOfBase_app (j₀ j : LocalPivotalStructure χ H) (t : Option A) :
    j.val.app (B t) =
    scaledIso (colour ((localPivotalEquivOfBase χ j₀ j).val) t) (j₀.val.app (B t)) := by
  let e := localPivotalEquivOfBase χ j₀
  have h : j = e.symm (e j) := (e.symm_apply_apply j).symm
  calc
    _ = (e.symm (e j)).val.app (B t) := congrArg (fun i : LocalPivotalStructure χ H => i.val.app (B t)) h
    _ = _ := signTwist_app χ j₀.val _ t

/-- Both dimensions of the simple in normalized strand coordinates. -/
theorem signed_strand_dimensions (ρ : Pivotal.Sign k) (t : Option A) :
    let d : k := if t.isNone then (ρ.val : k) * τ⁻¹ else 1
    let i := scaledIso (colour ρ.val t) (strandBidual χ H t)
    right i (𝟙 _) = d • 𝟙 (𝟙_ C) ∧ left i (𝟙 _) = d • 𝟙 (𝟙_ C) := by
  have hc : (colour ρ.val t)⁻¹ = colour ρ.val t := by
    cases t with
    | none => exact inv_eq_of_mul_eq_one_right (by simpa [sq, colour] using ρ.property)
    | some a => simp [colour]
  obtain ⟨hr,hl⟩ := strandBidual_dimensions χ (τ := τ) t
  have hr' (i : B t ≅ ((B t)ᘁ)ᘁ) (z : kˣ) :
      right (scaledIso z i) (𝟙 _) = (z:k) • right i (𝟙 _) := by simp [right, scaledIso]
  have hl' (i : B t ≅ ((B t)ᘁ)ᘁ) (z : kˣ) :
      left (scaledIso z i) (𝟙 _) = (↑z⁻¹:k) • left i (𝟙 _) := by simp [left, scaledIso]
  dsimp only
  rw [hr', hl', hr, hl, hc, smul_smul]
  cases t <;> simp [colour]

theorem signed_spherical (j₀ : 𝟭 C ≅ Pivotal.doubleDual C)
    (hs : ∀ t, j₀.app (B t) = strandBidual χ H t) (ρ : Pivotal.Sign k) (M : C) :
    SphericalAt (signTwist χ j₀ ρ) M := by
  apply spherical_of_simple_dimensions
  intro t
  change right ((signTwist χ j₀ ρ).app (B t)) _ = left _ _
  rw [signTwist_app, hs]
  obtain ⟨hr,hl⟩ := signed_strand_dimensions χ (τ := τ) ρ t
  exact hr.trans hl.symm

end TYSemigroups.Diagram.ErasedWord
