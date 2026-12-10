import TYSemigroups.VertexCupOverlaps
import TYSemigroups.PivotalBends

/-! The cup slides of (7E.3). The left bend uses the pivotal opposite
pairing; the right bend uses the original §7B pairing. Both are the
tensor adjunctions on the category of local diagram words. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.VertexSlides
open DualChannels PivotalBends PivotalCharacters
noncomputable section

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Object D
local notation:max "X" x:arg => ErasedWord.pos D (Word.one x)

/-- Colour of the strand times the forward overlap in the left cup slide. -/
def leftCoefficient (ρ : Pivotal.Sign k) (τ : k) (x y : Option A) : k :=
  (colour ρ.val x : k) * bendCoefficient τ x y

/-- Bend the first input with the opposite cup. Its flag is the component
of the pivotal structure on the first strand. -/
def leftBend (ρ : Pivotal.Sign k) {x y t : Option A} :
    Hom D ((Word.one x).append (.one y)) (.one t) ≃
      Hom D (.one y) ((Word.one (dualLabel x)).append (.one t)) := by
  letI := ErasedWord.positiveMonoidal J χ H
  letI := positivePreadditive χ H
  letI := positiveLinear χ H
  letI := flagPairing (reversePairing χ H x) (colour ρ.val x)
  exact tensorLeftHomEquiv (X y) (X (dualLabel x)) (X x) (X t)

/-- Bend the second input with the ordinary cup on the second strand. -/
def rightBend {x y t : Option A} :
    Hom D ((Word.one x).append (.one y)) (.one t) ≃
      Hom D (.one x) ((Word.one t).append (.one (dualLabel y))) := by
  letI := ErasedWord.positiveMonoidal J χ H
  letI := simplePairing χ H y
  exact tensorRightHomEquiv (X x) (X y) (X (dualLabel y)) (X t)

/-- Equation (7E.3), left bend of the original merge in the diagram quotient. -/
theorem leftBend_projection (ρ : Pivotal.Sign k) {x y t : Option A} (h : out x y t) :
    leftBend χ H ρ (projection χ h) = leftCoefficient ρ τ x y • splitting χ (bend_channel h) := by
  letI := ErasedWord.positiveMonoidal J χ H
  letI := positivePreadditive χ H
  letI := positiveLinear χ H
  let q := flagPairing (reversePairing χ H x) (colour ρ.val x)
  have ha : (α_ (X (dualLabel x)) (X x) (X y)).hom = 𝟙 _ := rfl
  change (λ_ (X y)).inv ≫ q.coevaluation' ▷ (X y) ≫ (α_ (X (dualLabel x)) (X x) (X y)).hom ≫
    (X (dualLabel x)) ◁ (show X x ⊗ X y ⟶ X t from projection χ h) = _
  rw [ha, Category.id_comp]
  dsimp only [q, flagPairing_cup]
  rw [reversePairing_cup, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  have hs : (colour ρ.val x)⁻¹ = colour ρ.val x := by
    cases x with
    | none => exact inv_eq_of_mul_eq_one_right (by simpa only [← sq, colour] using ρ.property)
    | some a => simp [colour]
  rw [hs]
  change (colour ρ.val x : k) • compQ D _ (compQ D _ _) = _
  rw [← compQ_assoc]
  change (colour ρ.val x : k) • leftCupRaw χ (τ := τ) h = _
  rw [leftCupRaw_eq χ h H, smul_smul]
  rfl

/-- Equation (7E.3), right bend of the original merge in the diagram quotient. -/
theorem rightBend_projection {x y t : Option A} (h : out x y t) :
    rightBend χ H (projection χ h) = bendCoefficient τ x y • splitting χ (bendRight_channel h) := by
  letI := ErasedWord.positiveMonoidal J χ H
  let p := simplePairing χ H y
  have ha : (α_ (X x) (X y) (X (dualLabel y))).inv = 𝟙 _ := rfl
  change (ρ_ (X x)).inv ≫ (X x) ◁ p.coevaluation' ≫ (α_ (X x) (X y) (X (dualLabel y))).inv ≫
    (show X x ⊗ X y ⟶ X t from projection χ h) ▷ (X (dualLabel y)) = _
  rw [ha, Category.id_comp]
  dsimp only [p]
  rw [simplePairing_cup]
  change compQ D _ (compQ D _ _) = _
  rw [← compQ_assoc]
  have hr : (ρ_ (X x)).inv = (ErasedWord.rightVertex D x).inv := by
    change (ErasedWord.rightContract D _).inv = _
    simp [ErasedWord.rightContract, Word.one]
  rw [hr]
  exact rightCupRaw_eq χ h H

omit [CommGroup A] [Fintype A] in
/-- Table (7E.4) in the order black–black, black–red, red–black, red–red. -/
theorem cupCoefficient_rows (ρ : Pivotal.Sign k) (a b : A) :
    let κ := fun x y => (leftCoefficient ρ τ x y, bendCoefficient τ x y)
    κ (some a) (some b) = (1, 1) ∧ κ (some a) none = (1, 1) ∧
      κ none (some b) = ((ρ.val : k), 1) ∧ κ none none = ((ρ.val : k) * τ, τ) := by
  simp [leftCoefficient, bendCoefficient, colour]

end
end TYSemigroups.Diagram.VertexSlides
