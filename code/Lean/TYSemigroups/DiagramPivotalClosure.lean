import TYSemigroups.RedLocalSnakes
import Mathlib.Tactic.FieldSimp

/-! Local closure of red diagrams. The second red leg is bent on the right.
All closed diagrams have the black boundary of the ideal identity. -/

namespace TYSemigroups.Diagram.PivotalClosure

open ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ
local notation "e" => Word.one (some I.localUnit)
local notation "idm" => ofRaw D (Raw.id (red (S := S)))
local infixr:80 " ≫ₚ " => compQ D

/-- Close a single red strand with the cup and the pivotal cap. -/
noncomputable def closeRed (ρ : k) (f : Hom D red red) : Hom D e e :=
  RedDuality.cup I χ I.localUnit rfl ≫ₚ tensorQ D f idm ≫ₚ
    (ρ • RedDuality.cap I χ I.localUnit rfl)

theorem closeRed_id (ρ : k) :
    closeRed I χ ρ idm = (ρ * τ⁻¹) • ofRaw D (.id e) := by
  have H : tensorQ D idm idm = ofRaw D (.id pair) := by
    rw [tensorQ_ofRaw]
    exact law_eq D (.tensor_id red red)
  simp only [closeRed, H, compQ_id_left, map_smul, RedDuality.loop, smul_smul]

theorem closeRed_smul (ρ c : k) (f : Hom D red red) :
    closeRed I χ ρ (c • f) = c • closeRed I χ ρ f := by
  simp only [closeRed, map_smul, LinearMap.smul_apply]
  exact smul_comm _ _ _

private abbrev redBlackUnit : outputs I none (some I.localUnit) :=
  ⟨none, by classical simp [outputs, FusionRules.simple]⟩

/-- Close the right strand of a two-red endomorphism. Open a black e-leg at
the right endpoint, insert the cup, then remove that leg with the pivotal cap. -/
noncomputable def partialPair (ρ : k) (f : Hom D pair pair) : Hom D red red :=
  (ofRaw D (.incl _ _ (redBlackUnit I)) ≫ₚ tensorQ D idm (RedDuality.cup I χ I.localUnit rfl)) ≫ₚ
    tensorQ D f idm ≫ₚ (tensorQ D idm (ρ • RedDuality.cap I χ I.localUnit rfl) ≫ₚ
      ofRaw D (.proj _ _ (redBlackUnit I)))

/-- The incoming and outgoing bends are the right trees with right channel e. -/
theorem partialPair_trees (ρ : k) (f : Hom D pair pair) :
    partialPair I χ ρ f =
      (ρ * τ⁻¹) • (IR D 1 ≫ₚ tensorQ D f idm ≫ₚ PR D 1) := by
  simp only [partialPair, RedDuality.cap, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  apply congrArg (compQ D (IR D 1))
  apply congrArg (compQ D (tensorQ D f idm))
  simp only [PR, rightFusion, tensorQ_ofRaw, compQ_ofRaw]
  rfl

variable (hτ : (Fintype.card A : k) * τ^2 = 1)

include hτ in
/-- Lemma 7F.1. The two bends contribute the two Fourier overlaps with
channel e. Their common value is τ. -/
theorem partialPair_binaryProjector (ρ : k) (hρ : ρ^2 = 1) (a : A) :
    partialPair I χ ρ (binaryProjector D a) = (ρ * τ⁻¹)⁻¹ • idm := by
  classical
  rw [partialPair_trees, ← left_pair_projector]
  change (ρ * τ⁻¹) • (IR D 1 ≫ₚ (PL D a ≫ₚ IL D a) ≫ₚ PR D 1) = _
  rw [compQ_assoc D (PL D a) (IL D a) (PR D 1),
    ← compQ_assoc D (IR D 1) (PL D a), overlap_right_left I χ a 1,
    overlap_left_right I χ hτ 1 a]
  simp only [map_smul, LinearMap.smul_apply, compQ_id_left, smul_smul,
    TYBicharacter.inverseFourier, TYBicharacter.fourier_apply, TYBicharacter.value,
    map_one, Units.val_one, inv_one, mul_one]
  congr 1
  have ht : τ ≠ 0 := by intro z; simp [z] at hτ
  have hp : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_right (by simpa only [← sq] using hρ)
  rw [mul_inv_rev, inv_inv, hp]
  field_simp
  ac_rfl

/-- Close both strands from the right. -/
noncomputable def closePair (ρ : k) (f : Hom D pair pair) : Hom D e e :=
  closeRed I χ ρ (partialPair I χ ρ f)

include hτ in
/-- The complete local closure of every channel projector is the identity of e. -/
theorem closePair_binaryProjector (ρ : k) (hρ : ρ^2 = 1) (a : A) :
    closePair I χ ρ (binaryProjector D a) = ofRaw D (.id e) := by
  have ht : τ ≠ 0 := by intro z; simp [z] at hτ
  have hp : ρ ≠ 0 := by intro z; simp [z] at hρ
  rw [closePair, partialPair_binaryProjector I χ hτ ρ hρ, closeRed_smul, closeRed_id,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero hp (inv_ne_zero ht)), one_smul]

end TYSemigroups.Diagram.PivotalClosure
