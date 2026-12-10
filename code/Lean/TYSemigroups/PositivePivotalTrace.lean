import TYSemigroups.PivotalComplexDimension
import TYSemigroups.LocalPivotalClassification
import TYSemigroups.ErasedSimpleModules

/-! The unique positive complex pivotal structure, detected by closing
the red identity in the actual additive local diagram category. -/
namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory MonoidalCategory

variable {A : Type*} [CommGroup A] [Fintype A]
variable (χ : TYBicharacter A ℂ) {τ : ℂ} [hn : Fact ((Fintype.card A : ℂ) * τ^2 = 1)]
local notation "H" => hn.out
local notation "I" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
local notation "m" => simpleSum I χ (τ := τ) none
noncomputable local instance positivePivotalTraceMonoidalCategory : MonoidalCategory C := additiveMonoidalCategory I χ H
noncomputable local instance positivePivotalTraceRigidCategory : RigidCategory C := groupIdealAdditiveRigid χ H

private theorem unit_smul_injective :
    Function.Injective (fun z : ℂ => z • 𝟙 (𝟙_ C)) := by
  intro c d hc
  have h := congrArg (fun f : (𝟙_ C) ⟶ (𝟙_ C) => f PUnit.unit PUnit.unit) hc
  change c • (𝟙 (𝟙_ C)) PUnit.unit PUnit.unit = d • (𝟙 (𝟙_ C)) PUnit.unit PUnit.unit at h
  rw [Mat_.id_apply_self] at h
  let e := emptyEndEquiv I χ H
  have h' := congrArg e h
  change e (c • (1 : emptyEnd I χ)) = e (d • 1) at h'
  simpa only [map_smul, map_one, smul_eq_mul, mul_one] using h'

/-- The complex positive pivotal structure, for either normalized τ. -/
noncomputable def positivePivotal : LocalPivotalStructure χ H :=
  (localPivotalEquiv χ H).symm (Pivotal.positiveSign H)

/-- Both closures of the red identity in the positive structure are the
positive real square root of the ideal order, times the identity at the local unit. -/
theorem positivePivotal_red_traces :
    let j := (positivePivotal χ (τ := τ)).val.app m
    let d : ℂ := ↑(Real.sqrt (Fintype.card A : ℝ))
    PivotalTrace.right j (𝟙 m) = d • 𝟙 (𝟙_ C) ∧
      PivotalTrace.left j (𝟙 m) = d • 𝟙 (𝟙_ C) := by
  have h := localPivotal_dimensions χ H (positivePivotal χ (τ := τ)) none
  simpa [positivePivotal, Pivotal.redDimension_positiveSign] using h

/-- A positive-real diagram loop singles out precisely the structure of sign τ√N. -/
theorem positive_redClosure_iff (j : LocalPivotalStructure χ H) :
    (∃ r : ℝ, 0 < r ∧ PivotalTrace.right (j.val.app m) (𝟙 m) = (r : ℂ) • 𝟙 (𝟙_ C)) ↔
      j = positivePivotal χ := by
  constructor
  · rintro ⟨r, hr, he⟩
    have hd := (localPivotal_dimensions χ H j none).1
    have eq : Pivotal.redDimension (localPivotalEquiv χ H j) τ = (r : ℂ) :=
      unit_smul_injective χ (hd.symm.trans he)
    apply (localPivotalEquiv χ H).injective
    rw [positivePivotal, Equiv.apply_symm_apply, ← Pivotal.redDimension_positive_iff H, eq]
    exact ⟨hr, rfl⟩
  · rintro rfl
    refine ⟨_, Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := A))),
      (positivePivotal_red_traces χ (τ := τ)).1⟩

end TYSemigroups.Diagram.ErasedWord
