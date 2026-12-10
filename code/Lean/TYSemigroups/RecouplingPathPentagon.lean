import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Module.BigOperators

/-! # The pentagon on four-leaf fusion paths

Postcompose the categorical pentagon with a right-comb fusion. Each of its five
edges is expanded by the three-object change of basis. The resulting identity
is in the original category and allows more than one intermediate channel. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.RecouplingPaths
variable {k C L : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype L]
  (X : L → C) (p : ∀ a b i, X a ⊗ X b ⟶ X i)
  (F : L → L → L → L → L → L → k)

/-- Left-comb projection on four leaves through the two labels e and f. -/
def leftFour (a b c d out e f : L) :
    ((X a ⊗ X b) ⊗ X c) ⊗ X d ⟶ X out :=
  ((p a b e ▷ X c ≫ p e c f) ▷ X d) ≫ p f d out

def FusionChange : Prop := ∀ a b c out j,
    (α_ (X a) (X b) (X c)).hom ≫ X a ◁ p b c j ≫ p a j out =
      ∑ i, F a b c out i j • (p a b i ▷ X c ≫ p i c out)

theorem projection_pentagon (changeBasis : FusionChange X p F) (a b c d out j l : L) :
    (∑ h, ∑ f, ∑ e, (F b c d l h j * F a h d out f l * F a b c f e h) •
      leftFour X p a b c d out e f) =
    ∑ e, ∑ f, (F a b j out e l * F e c d out f j) • leftFour X p a b c d out e f := by
  let t₁ (h f : L) := ((X a ◁ p b c h ≫ p a h f) ▷ X d) ≫ p f d out
  let t₂ (h : L) := X a ◁ (p b c h ▷ X d ≫ p h d l) ≫ p a l out
  let t₃ := X a ◁ (X b ◁ p c d j ≫ p b j l) ≫ p a l out
  let t₄ (e : L) := (tensorHom (p a b e) (p c d j)) ≫ p e j out
  have e₁ (h f : L) : (α_ (X a) (X b) (X c)).hom ▷ X d ≫ t₁ h f =
      ∑ e, F a b c f e h • leftFour X p a b c d out e f := by
    dsimp only [t₁,leftFour]
    rw [← Category.assoc, ← comp_whiskerRight,changeBasis]
    simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Linear.smul_comp]
  have e₂ (h : L) : (α_ (X a) (X b ⊗ X c) (X d)).hom ≫ t₂ h =
      ∑ f, F a h d out f l • t₁ h f := by
    dsimp only [t₁,t₂]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,changeBasis]
    simp only [Preadditive.comp_sum,Linear.comp_smul,comp_whiskerRight,Category.assoc]
  have e₃ : X a ◁ (α_ (X b) (X c) (X d)).hom ≫ t₃ =
      ∑ h, F b c d l h j • t₂ h := by
    dsimp only [t₂,t₃]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, changeBasis]
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sum_comp,Linear.smul_comp]
  have e₄ (e : L) : (α_ (X a ⊗ X b) (X c) (X d)).hom ≫ t₄ e =
      ∑ f, F e c d out f j • leftFour X p a b c d out e f := by
    dsimp only [t₄,leftFour]
    rw [tensorHom_def, Category.assoc, ← associator_naturality_left_assoc,changeBasis]
    simp only [Preadditive.comp_sum,Linear.comp_smul,comp_whiskerRight,Category.assoc]
  have e₅ : (α_ (X a) (X b) (X c ⊗ X d)).hom ≫ t₃ =
      ∑ e, F a b j out e l • t₄ e := by
    dsimp only [t₃,t₄]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,changeBasis]
    simp only [Preadditive.comp_sum,Linear.comp_smul,tensorHom_def',Category.assoc]
  have pent := congrArg (fun z => z ≫ t₃) (pentagon (X a) (X b) (X c) (X d))
  dsimp only at pent
  simp only [Category.assoc, e₃, e₂, e₁, e₅, e₄, Preadditive.comp_sum,
    Linear.comp_smul, smul_smul, Finset.smul_sum] at pent
  simpa only [mul_assoc] using pent

end TYSemigroups.RecouplingPaths
