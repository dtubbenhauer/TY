import TYSemigroups.RedLocalSnakes
import TYSemigroups.StrandPairing
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # The exact pairing of the red strand (Lemma 7B.2)

When the black label at the cup is the monoidal unit, the two overlap
calculations are the triangle identities for the positive diagram category.
-/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Field k] [Fintype A] [Fintype S]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
local notation "m" => pos D (Word.one none)

/-- The cup and cap of the self-dual red strand, with the actual unitors
and associator of the diagram category. In the group-ideal category take
the identity inclusion of the group, so that the unit hypothesis is reflexive. -/
noncomputable def redPositivePairing (he : I.incl 1 = 1) :
    letI := positiveMonoidal I χ hτ
    ExactPairing m m := by
  letI := positiveMonoidal I χ hτ
  refine ⟨RedDuality.cup I χ 1 he, RedDuality.cap I χ 1 he, ?_, ?_⟩
  · apply (cancel_epi (ρ_ m).inv).mp
    apply (cancel_mono (λ_ m).hom).mp
    have h := RedDuality.right_left_snake I χ hτ 1 he
    have ha : (α_ m m m).inv = 𝟙 (m ⊗ (m ⊗ m)) := rfl
    rw [ha, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc]
    change ((rightContract D (.one none)).inv ≫ _) ≫ _ ≫ (leftContract D (.one none)).hom = 𝟙 m
    simp only [Word.one, leftContract, rightContract]
    exact h
  · apply (cancel_epi (λ_ m).inv).mp
    apply (cancel_mono (ρ_ m).hom).mp
    have h := RedDuality.left_right_snake I χ hτ 1 he
    have ha : (α_ m m m).hom = 𝟙 ((m ⊗ m) ⊗ m) := rfl
    rw [ha, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc]
    change ((leftContract D (.one none)).inv ≫ _) ≫ _ ≫ (rightContract D (.one none)).hom = 𝟙 m
    simp only [Word.one, leftContract, rightContract]
    exact h

/-- Self-duality of the reduced red strand for a coincident global and
local unit. The underlying positive diagrams are the cup and cap above. -/
noncomputable def redStrandPairing (he : I.incl 1 = 1) :
    letI := monoidal I χ hτ
    ExactPairing (strandObject I χ (τ := τ) none) (strandObject I χ (τ := τ) none) :=
  singleStrandPairing I χ hτ none none (redPositivePairing I χ hτ he)

/-- The representative of the reduced cup is the generating splitting,
with the canonical identification of its two-red target boundary. -/
theorem redStrandPairing_cup (he : I.incl 1 = 1) :
    letI := monoidal I χ hτ
    (redStrandPairing I χ hτ he).coevaluation' =
      (show Hom D [] (strand none ++ strand none) from
        (RedDuality.cup I χ 1 he : pos D (.one (some 1)) ⟶ pos D ThreeRedTrees.pair) ≫
          (pairingBoundary I χ (τ := τ) none none).inv) := rfl

/-- The representative of the reduced cap is the fusion scaled by τ⁻¹,
with the inverse boundary identification. -/
theorem redStrandPairing_cap (he : I.incl 1 = 1) :
    letI := monoidal I χ hτ
    (redStrandPairing I χ hτ he).evaluation' =
      (show Hom D (strand none ++ strand none) [] from
        (pairingBoundary I χ (τ := τ) none none).hom ≫
          (RedDuality.cap I χ 1 he : pos D ThreeRedTrees.pair ⟶ pos D (.one (some 1)))) := rfl

/-- The loop at the actual empty boundary in the reduced category. -/
theorem redStrandPairing_loop (he : I.incl 1 = 1) :
    letI := monoidal I χ hτ
    (redStrandPairing I χ hτ he).coevaluation' ≫ (redStrandPairing I χ hτ he).evaluation' =
      τ⁻¹ • 𝟙 (𝟙_ (Object D)) := by
  letI := monoidal I χ hτ
  rw [redStrandPairing_cup, redStrandPairing_cap]
  let j := pairingBoundary I χ (τ := τ) none none
  change ((RedDuality.cup I χ 1 he : pos D (.one (some 1)) ⟶ _) ≫ j.inv) ≫
    j.hom ≫ RedDuality.cap I χ 1 he = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact RedDuality.loop I χ 1 he

end TYSemigroups.Diagram.ErasedWord
