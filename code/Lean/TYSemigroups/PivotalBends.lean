import TYSemigroups.ErasedDualChannels
import TYSemigroups.PivotalCharacters
import TYSemigroups.PivotalSimpleTrace

/-! Straightening oriented bends in §7E. The pivotal pairing on the opposite
side of a simple carries an inverse flag on the cup and a flag on the cap. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.PivotalBends

section Pairings
variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Straighten the snake through the first member of an exact pair. -/
def snakeFirst {X Y : C} (p : ExactPairing X Y) : X ⟶ X :=
  (λ_ X).inv ≫ p.coevaluation' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p.evaluation' ≫ (ρ_ X).hom

/-- Straighten the snake through its dual strand, with the other orientation. -/
def snakeSecond {X Y : C} (p : ExactPairing X Y) : Y ⟶ Y :=
  (ρ_ Y).inv ≫ Y ◁ p.coevaluation' ≫ (α_ Y X Y).inv ≫ p.evaluation' ▷ Y ≫ (λ_ Y).hom

theorem snakeFirst_eq {X Y : C} (p : ExactPairing X Y) : snakeFirst p = 𝟙 X := by
  unfold snakeFirst
  rw [← Category.assoc _ _ ((ρ_ X).hom), ← Category.assoc _ _ (_ ≫ (ρ_ X).hom)]
  simp [Category.assoc, reassoc_of% p.evaluation_coevaluation']

theorem snakeSecond_eq {X Y : C} (p : ExactPairing X Y) : snakeSecond p = 𝟙 Y := by
  unfold snakeSecond
  simp [reassoc_of% p.coevaluation_evaluation']

/-- Opposite cup and cap for the bidual component of a pivotal structure,
before identifying the dual object with a simple label. -/
def oppositeChosen {X : C} [HasRightDual X] [HasRightDual (Xᘁ)]
    (j : X ≅ (Xᘁ)ᘁ) : ExactPairing (Xᘁ) X :=
  @exactPairingCongrRight C _ _ (Xᘁ) X ((Xᘁ)ᘁ) (HasRightDual.exact (X := Xᘁ)) j

theorem chosen_four_snakes {X : C} [HasRightDual X] [HasRightDual (Xᘁ)] (j : X ≅ (Xᘁ)ᘁ) :
    snakeFirst (HasRightDual.exact (X := X)) = 𝟙 X ∧
    snakeSecond (HasRightDual.exact (X := X)) = 𝟙 (Xᘁ) ∧
    snakeFirst (oppositeChosen j) = 𝟙 (Xᘁ) ∧ snakeSecond (oppositeChosen j) = 𝟙 X :=
  ⟨snakeFirst_eq _, snakeSecond_eq _, snakeFirst_eq _, snakeSecond_eq _⟩

variable {k : Type*} [Field k] [Preadditive C] [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Multiply a cap by an invertible scalar and its cup by the inverse. -/
def flagPairing {Y X : C} (q : ExactPairing Y X) (z : kˣ) : ExactPairing Y X where
  coevaluation' := (↑z⁻¹ : k) • q.coevaluation'
  evaluation' := (z : k) • q.evaluation'
  coevaluation_evaluation' := by
    simpa [Linear.smul_comp, Linear.comp_smul, smul_smul] using q.coevaluation_evaluation'
  evaluation_coevaluation' := by
    simpa [Linear.smul_comp, Linear.comp_smul, smul_smul] using q.evaluation_coevaluation'

@[simp] theorem flagPairing_cup {Y X : C} (q : ExactPairing Y X) (z : kˣ) :
    (flagPairing q z).coevaluation' = (↑z⁻¹ : k) • q.coevaluation' := rfl

@[simp] theorem flagPairing_cap {Y X : C} (q : ExactPairing Y X) (z : kˣ) :
    (flagPairing q z).evaluation' = (z : k) • q.evaluation' := rfl

/-- The inverse left bend uses the cap of precisely the pairing used in the cup slide. -/
theorem leftCap_of_cup {S R' R T : C} (q : ExactPairing R' R) (p : R ⊗ S ⟶ T)
    (i : S ⟶ R' ⊗ T) {c : k} (hc : c ≠ 0)
    (h : @tensorLeftHomEquiv C _ _ S R' R T q p = c • i) :
    (@tensorLeftHomEquiv C _ _ S R' R T q).symm i = c⁻¹ • p := by
  letI := q
  apply (tensorLeftHomEquiv S R' R T).injective
  rw [Equiv.apply_symm_apply]
  have hlin : (tensorLeftHomEquiv S R' R T) (c⁻¹ • p) = c⁻¹ • (tensorLeftHomEquiv S R' R T) p := by
    simp [tensorLeftHomEquiv, Linear.comp_smul]
  rw [hlin, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The inverse right bend uses the ordinary evaluation on the final strand. -/
theorem rightCap_of_cup {R S S' T : C} (q : ExactPairing S S') (p : R ⊗ S ⟶ T)
    (i : R ⟶ T ⊗ S') {c : k} (hc : c ≠ 0)
    (h : @tensorRightHomEquiv C _ _ R S S' T q p = c • i) :
    (@tensorRightHomEquiv C _ _ R S S' T q).symm i = c⁻¹ • p := by
  letI := q
  apply (tensorRightHomEquiv R S S' T).injective
  rw [Equiv.apply_symm_apply]
  have hlin : (tensorRightHomEquiv R S S' T) (c⁻¹ • p) = c⁻¹ • (tensorRightHomEquiv R S S' T) p := by
    simp [tensorRightHomEquiv, Linear.comp_smul]
  rw [hlin, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Pairings

open DualChannels
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Diagram.Object D
local notation "singleL" x => ErasedWord.pos D (Word.one x)

/-- The positive diagram tensor is additive on either side. -/
theorem positivePreadditive :
    letI := ErasedWord.positiveMonoidal J χ hτ
    MonoidalPreadditive C := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  constructor
  · intro X Y Z; exact map_zero ((tensorQ D) (𝟙 X))
  · intro X Y Z
    change (tensorQ D 0) (𝟙 X) = 0
    rw [map_zero]; rfl
  · intro X Y Z f g; exact map_add ((tensorQ D) (𝟙 X)) f g
  · intro X Y Z f g
    change (tensorQ D (f + g)) (𝟙 X) = _
    rw [map_add]; rfl

/-- Scalar multiplication commutes with juxtaposition on either side. -/
theorem positiveLinear :
    letI := ErasedWord.positiveMonoidal J χ hτ
    letI := positivePreadditive χ hτ
    MonoidalLinear k C := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  letI := positivePreadditive χ hτ
  constructor
  · intro X Y Z r f; exact ((tensorQ D) (𝟙 X)).map_smul r f
  · intro r X Y f Z
    change (tensorQ D (r • f)) (𝟙 Z) = _
    rw [map_smul]; rfl

noncomputable abbrev reversePairing (x : Option A) :=
  oppositeSimplePairing χ hτ x

theorem reversePairing_cup (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (reversePairing χ hτ x).coevaluation' = splitting χ (eval_channel x) := by
  cases x <;> rfl

/-- All four snakes at a positive simple; the two flagged bends use the
opposite strand pairing and the colour of the chosen sign. -/
theorem fourSnakes (ρ : Pivotal.Sign k) (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    letI := positivePreadditive χ hτ
    letI := positiveLinear χ hτ
    let p := simplePairing χ hτ x
    let q := flagPairing (reversePairing χ hτ x) (PivotalCharacters.colour ρ.val x)
    snakeFirst p = 𝟙 (singleL x) ∧ snakeSecond p = 𝟙 (singleL (dualLabel x)) ∧
      snakeFirst q = 𝟙 (singleL (dualLabel x)) ∧ snakeSecond q = 𝟙 (singleL x) :=
by
  letI := ErasedWord.positiveMonoidal J χ hτ
  letI := positivePreadditive χ hτ
  letI := positiveLinear χ hτ
  exact ⟨snakeFirst_eq _, snakeSecond_eq _, snakeFirst_eq _, snakeSecond_eq _⟩

end TYSemigroups.Diagram.PivotalBends
