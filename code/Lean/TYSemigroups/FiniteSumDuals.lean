import TYSemigroups.ErasedMonoidalConstraints
import TYSemigroups.ErasedMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Duals of finite sums of diagram words

Pair corresponding summands. The cup and cap matrices have entries on the
diagonal of the pair of indices. In either snake the intermediate summand
must agree at all three positions, leaving the snake for that word.
-/

noncomputable section

namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory MonoidalCategory

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]

local notation "D" => globalRelations I χ τ
local notation "hτ" => hn.out
local instance wordMonoidal : MonoidalCategory (Object D) := monoidal I χ hτ
local instance matrixMonoidal : MonoidalCategory (Mat_ (Object D)) := additiveMonoidalCategory I χ hτ

variable {ι : Type} [Fintype ι]
variable (X Y : ι → Object (globalRelations I χ τ))
variable (P : ∀ i, ExactPairing (X i) (Y i))

private abbrev tuple {C : Type*} [Category C] [Preadditive C] (X : ι → C) : Mat_ C := ⟨ι, X⟩

/-- On two unequal summands the cup is zero. -/
noncomputable def sumCup : 𝟙_ (Mat_ (Object D)) ⟶ sumTensorObj D (tuple X) (tuple Y) := by
  classical
  exact fun _ ij => if h : ij.1 = ij.2 then
    (P ij.1).coevaluation' ≫ eqToHom (congrArg (fun j => X ij.1 ⊗ Y j) h) else 0

/-- The contraction of a finite sum pairs only equal summands. -/
noncomputable def sumCap : sumTensorObj D (tuple Y) (tuple X) ⟶ 𝟙_ (Mat_ (Object D)) := by
  classical
  exact fun ij _ => if h : ij.1 = ij.2 then
    eqToHom (congrArg (fun j => Y ij.1 ⊗ X j) h.symm) ≫ (P ij.1).evaluation' else 0

private lemma word_tensor_zero_right {X Y U V : Object D} (f : X ⟶ Y) :
    f ⊗ (0 : U ⟶ V) = 0 := by
  change (appendContract D _ _).inv ≫ tensorQ D f 0 ≫ _ = 0
  simp

private lemma word_tensor_zero_left {X Y U V : Object D} (g : U ⟶ V) :
    (0 : X ⟶ Y) ⊗ g = 0 := by
  change (appendContract D _ _).inv ≫ tensorQ D 0 g ≫ _ = 0
  simp

private lemma assoc_entry_post {L M N Z : Mat_ (Object D)}
    (f : L ⊗ (M ⊗ N) ⟶ Z) (i j k l) :
    ((α_ L M N).hom ≫ f) ((i,j),k) l =
      (α_ (L.X i) (M.X j) (N.X k)).hom ≫ f (i,(j,k)) l := by
  rw [monoidal_associator_eq I χ hτ, monoidal_associator I χ hτ]
  apply permuteMap_post

private lemma assoc_inv_entry_post {L M N Z : Mat_ (Object D)}
    (f : (L ⊗ M) ⊗ N ⟶ Z) (i j k l) :
    ((α_ L M N).inv ≫ f) (i,(j,k)) l =
      (α_ (L.X i) (M.X j) (N.X k)).inv ≫ f ((i,j),k) l := by
  have h : (α_ (L.X i) (M.X j) (N.X k)).inv =
      eqToHom (congrArg (Object.mk (R := D)) (List.append_assoc _ _ _).symm) := by
    symm
    apply Iso.inv_ext'
    rw [monoidal_associator I χ hτ]
    simp
  rw [monoidal_associator_eq I χ hτ, h]
  change (permuteMap _ _ ≫ f) _ _ = _
  rw [permuteMap_post]
  simp
  rfl


private lemma wordLeft (Z : Object D) :
    λ_ Z = eqToIso (show (𝟙_ (Object D)) ⊗ Z = Z from rfl) :=
  Iso.ext (monoidal_leftUnitor I χ hτ Z)

private lemma wordRight (Z : Object D) :
    ρ_ Z = eqToIso (congrArg (Object.mk (R := D)) (List.append_nil Z.word)) :=
  Iso.ext (monoidal_rightUnitor I χ hτ Z)

private lemma unitorLR (M : Mat_ (Object D)) (i j : M.ι) :
    ((λ_ M).hom ≫ (ρ_ M).inv) (PUnit.unit,i) (j,PUnit.unit) =
      (λ_ (M.X i)).hom ≫ (𝟙 M) i j ≫ (ρ_ (M.X j)).inv := by
  classical
  rw [monoidal_leftUnitor_eq I χ hτ, monoidal_rightUnitor_eq I χ hτ,
    wordLeft I χ, wordRight I χ]
  change (permuteMap _ _ ≫ _) _ _ = _
  rw [permuteMap_post]
  by_cases hij : i = j
  · subst j
    simp [sumRightUnitor, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap]
    exact Category.id_comp _
  · have hpair : (i, PUnit.unit.{1}) ≠ (j, PUnit.unit.{1}) := fun h => hij (congrArg Prod.fst h)
    simp [sumRightUnitor, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap, Mat_.id_apply_of_ne M i j hij, hij, hpair]

private lemma unitorRL (M : Mat_ (Object D)) (i j : M.ι) :
    ((ρ_ M).hom ≫ (λ_ M).inv) (i,PUnit.unit) (PUnit.unit,j) =
      (ρ_ (M.X i)).hom ≫ (𝟙 M) i j ≫ (λ_ (M.X j)).inv := by
  classical
  rw [monoidal_leftUnitor_eq I χ hτ, monoidal_rightUnitor_eq I χ hτ,
    wordLeft I χ, wordRight I χ]
  change (permuteMap _ _ ≫ _) _ _ = _
  rw [permuteMap_post]
  by_cases hij : i = j
  · subst j
    simp [sumLeftUnitor, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap]
    rfl
  · have hpair : (PUnit.unit.{1}, i) ≠ (PUnit.unit.{1}, j) := fun h => hij (congrArg Prod.snd h)
    simp [sumLeftUnitor, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap, Mat_.id_apply_of_ne M i j hij, hij, hpair]

local notation "cup" => sumCup I χ X Y P
local notation "cap" => sumCap I χ X Y P

private theorem sumSnakeX :
    cup ▷ tuple X ≫ (α_ (tuple X) (tuple Y) (tuple X)).hom ≫ tuple X ◁ cap =
      (λ_ (tuple X)).hom ≫ (ρ_ (tuple X)).inv := by
  classical
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,i⟩ ⟨j,⟨⟩⟩
  rw [unitorLR I χ, Mat_.comp_apply]
  erw [Finset.sum_eq_single (((i,i),i) : ((tuple X ⊗ tuple Y) ⊗ tuple X).ι)]
  · rw [assoc_entry_post I χ]
    change (cup PUnit.unit (i,i) ⊗ (𝟙 (tuple X)) i i) ≫ _ ≫
        ((𝟙 (tuple X)) i j ⊗ cap (i,i) PUnit.unit) = _
    by_cases h : i = j
    · subst j
      simpa only [sumCup, sumCap, dif_pos rfl, eqToHom_refl, Category.comp_id,
        Category.id_comp, Mat_.id_apply_self, id_tensorHom, tensorHom_id] using
        (P i).evaluation_coevaluation'
    · simp [Mat_.id_apply_of_ne (tuple X) i j h, word_tensor_zero_left]
  · rintro ⟨⟨a,b⟩,c⟩ _ hne
    rw [assoc_entry_post I χ]
    change (cup PUnit.unit (a,b) ⊗ (𝟙 (tuple X)) i c) ≫ _ ≫
        ((𝟙 (tuple X)) a j ⊗ cap (b,c) PUnit.unit) = 0
    by_cases hic : i = c
    · subst c
      by_cases hab : a = b
      · subst b
        have hai : a ≠ i := by rintro rfl; exact hne rfl
        simp [sumCap, hai, word_tensor_zero_right]
      · simp [-tensorHom_id, sumCup, hab, word_tensor_zero_left]
        rw [← MonoidalCategory.tensorHom_id, word_tensor_zero_left I χ, Limits.zero_comp]
    · simp [Mat_.id_apply_of_ne (tuple X) i c hic, word_tensor_zero_right]
  · simp

private theorem sumSnakeY :
    tuple Y ◁ cup ≫ (α_ (tuple Y) (tuple X) (tuple Y)).inv ≫ cap ▷ tuple Y =
      (ρ_ (tuple Y)).hom ≫ (λ_ (tuple Y)).inv := by
  classical
  apply Mat_.hom_ext
  rintro ⟨i,⟨⟩⟩ ⟨⟨⟩,j⟩
  rw [unitorRL I χ, Mat_.comp_apply]
  erw [Finset.sum_eq_single ((i,(i,i)) : (tuple Y ⊗ (tuple X ⊗ tuple Y)).ι)]
  · rw [assoc_inv_entry_post I χ]
    change ((𝟙 (tuple Y)) i i ⊗ cup PUnit.unit (i,i)) ≫ _ ≫
        (cap (i,i) PUnit.unit ⊗ (𝟙 (tuple Y)) i j) = _
    by_cases h : i = j
    · subst j
      simpa only [sumCup, sumCap, dif_pos rfl, eqToHom_refl, Category.comp_id,
        Category.id_comp, Mat_.id_apply_self, id_tensorHom, tensorHom_id] using
        (P i).coevaluation_evaluation'
    · simp [Mat_.id_apply_of_ne (tuple Y) i j h, word_tensor_zero_right]
  · rintro ⟨a,b,c⟩ _ hne
    rw [assoc_inv_entry_post I χ]
    change ((𝟙 (tuple Y)) i a ⊗ cup PUnit.unit (b,c)) ≫ _ ≫
        (cap (a,b) PUnit.unit ⊗ (𝟙 (tuple Y)) c j) = 0
    by_cases hia : i = a
    · subst a
      by_cases hbc : b = c
      · subst c
        have hib : i ≠ b := by rintro rfl; exact hne rfl
        simp [sumCap, hib, word_tensor_zero_left]
      · simp [-id_tensorHom, sumCup, hbc, word_tensor_zero_right]
    · simp [Mat_.id_apply_of_ne (tuple Y) i a hia, word_tensor_zero_left]
  · simp

/-- The exact pairing of formal sums given by their diagonal cups and caps.
The indices may be empty. -/
noncomputable def finiteSumExactPairing {A S k : Type*} [CommGroup A] [Monoid S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} (hnorm : (Fintype.card A : k) * τ ^ 2 = 1)
    {ι : Type} [Fintype ι] (X Y : ι → Object (globalRelations I χ τ))
    (P : letI := monoidal I χ hnorm
         ∀ i, ExactPairing (X i) (Y i)) :
    letI := additiveMonoidalCategory I χ hnorm
    ExactPairing (Mat_.mk ι X) (Mat_.mk ι Y) := by
  letI : Fact ((Fintype.card A : k) * τ ^ 2 = 1) := ⟨hnorm⟩
  exact ⟨sumCup I χ X Y P, sumCap I χ X Y P, sumSnakeY I χ X Y P, sumSnakeX I χ X Y P⟩

end TYSemigroups.Diagram.ErasedWord
