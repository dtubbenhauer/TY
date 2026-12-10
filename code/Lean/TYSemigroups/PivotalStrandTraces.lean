import TYSemigroups.PivotalSimpleTrace
import TYSemigroups.AmbientRigidityCriterion
import TYSemigroups.ErasedMonoidalLinear

/-! Evaluate the simple traces with the biduals of the r05 rigid structure.
The identification of the simple with its bidual is made using the specified
strand pairings in both orientations. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Fintype A] [Monoid S] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "hτ" => hn.out
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
noncomputable local instance wordMon : MonoidalCategory (Object D) := monoidal I χ hτ
noncomputable local instance sumMon : MonoidalCategory C := additiveMonoidalCategory I χ hτ

/-- The loop of two singleton pairing matrices has precisely one summand. -/
theorem singleton_pairing_loop {X Y : Object D} (p : ExactPairing X Y) (q : ExactPairing Y X)
    (c : k) (H : p.coevaluation' ≫ q.evaluation' = c • 𝟙 (𝟙_ (Object D))) :
    (singletonSumPairing I χ hτ X Y p).coevaluation' ≫
      (singletonSumPairing I χ hτ Y X q).evaluation' = c • 𝟙 (𝟙_ C) := by
  classical
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [Mat_.comp_apply]
  change (∑ j : PUnit.{1} × PUnit.{1}, (singletonSumPairing I χ hτ X Y p).coevaluation' PUnit.unit j ≫
    (singletonSumPairing I χ hτ Y X q).evaluation' j PUnit.unit) = c • (𝟙 (𝟙_ C)) PUnit.unit PUnit.unit
  letI : Unique (PUnit.{1} × PUnit.{1}) := ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun ⟨⟨⟩, ⟨⟩⟩ => rfl⟩
  rw [Fintype.sum_unique, Mat_.id_apply_self]
  simpa [singletonSumPairing, finiteSumExactPairing, sumCup, sumCap, Mat_.id_apply_self] using H

/-- Inverse-labelled black cup and opposite cap are the inverse and forward
maps of a single binary fusion isomorphism. -/
theorem blackStrand_opposite_loop (a : Sˣ) :
    (blackUnitPairing I χ hτ a).coevaluation' ≫
      (blackUnitPairing I χ hτ a⁻¹).evaluation' = 𝟙 (𝟙_ (Object D)) := by
  unfold blackUnitPairing
  rw [singleStrandPairing_cup, singleStrandPairing_cap]
  let z := pairingBoundary I χ (τ := τ) (some (a : S)) (some (↑a⁻¹ : S))
  let v := blackProductIso I χ (τ := τ) (a : S) (↑a⁻¹ : S) 1 a.mul_inv
  change (v.inv ≫ z.inv) ≫ z.hom ≫ v.hom = 𝟙 _
  simp

section Local
local notation "J" => GroupIdeal.whole A
local notation "L" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)
noncomputable local instance strandRigid : RigidCategory L := groupIdealAdditiveRigid χ hτ
local instance strandMonAdd : MonoidalPreadditive L := additiveMonoidalPreadditive J χ hτ
local instance strandMonLin : MonoidalLinear k L := additiveMonoidalLinear J χ hτ

private noncomputable abbrev localRedPair :=
  singletonSumPairing J χ hτ _ _ (redStrandPairing J χ hτ rfl)
private def labelUnit (a : A) : Aˣ := ⟨a, a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩

/-- The identification with the actual chosen double dual on a single strand,
in the paper's mutual cup and cap coordinates. -/
noncomputable def strandBidual (H : (Fintype.card A : k) * τ^2 = 1) (t : Option A) :
    letI := additiveMonoidalCategory J χ H
    letI := groupIdealAdditiveRigid χ H
    B t ≅ ((B t)ᘁ)ᘁ := by
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨H⟩
  cases t with
  | none => exact PivotalTrace.pairBidual (localRedPair χ) (localRedPair χ)
  | some a =>
    exact PivotalTrace.pairBidual (ambientBlackUnitPairing J χ H (labelUnit a))
      (ambientBlackUnitPairing J χ H (labelUnit a)⁻¹)

theorem localRedPair_loop :
    (localRedPair χ (τ := τ)).coevaluation' ≫ (localRedPair χ).evaluation' = τ⁻¹ • 𝟙 (𝟙_ L) :=
  singleton_pairing_loop J χ _ _ _ (redStrandPairing_loop J χ hτ rfl)

theorem localBlackPair_loop (u : Aˣ) :
    (ambientBlackUnitPairing J χ hτ u).coevaluation' ≫
      (ambientBlackUnitPairing J χ hτ u⁻¹).evaluation' = 𝟙 (𝟙_ L) := by
  have h := @singleton_pairing_loop A A k _ _ _ _ _ J χ τ hn _ _
    (blackUnitPairing J χ hτ u) (blackUnitPairing J χ hτ u⁻¹) (1:k)
    (by rw [one_smul, blackStrand_opposite_loop])
  simpa only [one_smul] using h

/-- Closing the simple bidual identification in either orientation recovers
the black inverse-pair loop or the normalized red loop. -/
theorem strandBidual_dimensions (t : Option A) :
    let d : k := if t.isNone then τ⁻¹ else 1
    PivotalTrace.right (strandBidual χ hτ t) (𝟙 _) = d • 𝟙 (𝟙_ L) ∧
    PivotalTrace.left (strandBidual χ hτ t) (𝟙 _) = d • 𝟙 (𝟙_ L) := by
  cases t with
  | none =>
    exact ⟨(PivotalTrace.right_pairBidual_id _ _).trans (localRedPair_loop χ),
      (PivotalTrace.left_pairBidual_id _ _).trans (localRedPair_loop χ)⟩
  | some a =>
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, one_smul]
    exact ⟨(PivotalTrace.right_pairBidual_id _ _).trans (localBlackPair_loop χ (labelUnit a)),
      (PivotalTrace.left_pairBidual_id _ _).trans (by
        simpa only [inv_inv] using localBlackPair_loop χ (labelUnit a)⁻¹)⟩

end Local
end TYSemigroups.Diagram.ErasedWord
