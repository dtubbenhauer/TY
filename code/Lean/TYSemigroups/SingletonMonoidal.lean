import TYSemigroups.ErasedMonoidalConstraints
import TYSemigroups.PivotalTransport
import TYSemigroups.AmbientRigidityCriterion

/-! The singleton inclusion of reduced diagram words into finite sums.
Its tensorator removes the redundant pair of singleton summand indices.
Its action on the duality maps is the singleton pairing used in the rigid structure. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "D" => globalRelations I χ τ
local notation "W" => Object D
local notation "K" => Mat_.embedding W
local notation "hτ" => hn.out
noncomputable local instance wMon : MonoidalCategory W := monoidal I χ hτ
noncomputable local instance mMon : MonoidalCategory (Mat_ W) := additiveMonoidalCategory I χ hτ

/-- Tensor comparison identifying a pair of singleton indices with one index. -/
noncomputable def singletonTensorIso (X Y : W) : (K).obj X ⊗ (K).obj Y ≅ (K).obj (X ⊗ Y) where
  hom _ _ := 𝟙 _
  inv _ _ := 𝟙 _
  hom_inv_id := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    rw [Mat_.comp_apply, Mat_.id_apply_self]
    simp
  inv_hom_id := by
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [Mat_.comp_apply, Mat_.id_apply_self]
    change (∑ _ : PUnit.{1} × PUnit.{1}, 𝟙 _ ≫ 𝟙 _) = _
    simp

private theorem whisker_single_left {X Y : W} (f : X ⟶ Y) (Z : W) :
    (K).map f ▷ (K).obj Z ≫ (singletonTensorIso I χ Y Z).hom =
      (singletonTensorIso I χ X Z).hom ≫ (K).map (f ▷ Z) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp only [Mat_.comp_apply]
  change (∑ j : PUnit.{1} × PUnit.{1}, (f ⊗ (𝟙 ((K).obj Z)) PUnit.unit j.2) ≫ 𝟙 _) =
    ∑ _ : PUnit.{1}, 𝟙 _ ≫ f ▷ Z
  simp

private theorem whisker_single_right {X Y : W} (Z : W) (f : X ⟶ Y) :
    (K).obj Z ◁ (K).map f ≫ (singletonTensorIso I χ Z Y).hom =
      (singletonTensorIso I χ Z X).hom ≫ (K).map (Z ◁ f) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp only [Mat_.comp_apply]
  change (∑ j : PUnit.{1} × PUnit.{1}, (((𝟙 ((K).obj Z)) PUnit.unit j.1) ⊗ f) ≫ 𝟙 _) =
    ∑ _ : PUnit.{1}, 𝟙 _ ≫ Z ◁ f
  simp

private theorem sum₂ {T : Type*} [AddCommMonoid T] (f : PUnit.{1} × PUnit.{1} → T) :
    ∑ x, f x = f (PUnit.unit,PUnit.unit) := by
  letI := uniqueOfSubsingleton (PUnit.unit,PUnit.unit)
  exact Fintype.sum_unique f
private theorem sum₃ {T : Type*} [AddCommMonoid T] (f : PUnit.{1} × (PUnit.{1} × PUnit.{1}) → T) :
    ∑ x, f x = f (PUnit.unit,PUnit.unit,PUnit.unit) := by
  letI := uniqueOfSubsingleton (PUnit.unit,PUnit.unit,PUnit.unit)
  exact Fintype.sum_unique f

private theorem single_assoc (X Y Z : W) :
    (singletonTensorIso I χ X Y).hom ▷ (K).obj Z ≫ (singletonTensorIso I χ (X ⊗ Y) Z).hom ≫
      (K).map (α_ X Y Z).hom =
    (α_ ((K).obj X) ((K).obj Y) ((K).obj Z)).hom ≫ (K).obj X ◁ (singletonTensorIso I χ Y Z).hom ≫
      (singletonTensorIso I χ X (Y ⊗ Z)).hom := by
  rw [monoidal_associator_eq I χ hτ, monoidal_associator I χ hτ]
  apply Mat_.hom_ext
  rintro ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩ ⟨⟩
  simp only [Mat_.comp_apply]
  simp [sumAssociator, permuteIso, permuteMap, singletonTensorIso, sumTensorMap]
  erw [sum₂, sum₃, sum₂]
  rw [if_pos (by rfl)]
  change (𝟙 (X ⊗ Y) ⊗ (𝟙 ((K).obj Z)) PUnit.unit PUnit.unit) ≫ _ =
    _ ≫ ((𝟙 ((K).obj X)) PUnit.unit PUnit.unit ⊗ 𝟙 (Y ⊗ Z))
  rw [Mat_.id_apply_self, Mat_.id_apply_self]
  simp

private theorem single_left (X : W) :
    (λ_ ((K).obj X)).hom = (𝟙 ((K).obj (𝟙_ W))) ▷ (K).obj X ≫
      (singletonTensorIso I χ (𝟙_ W) X).hom ≫ (K).map (λ_ X).hom := by
  rw [monoidal_leftUnitor_eq I χ hτ, monoidal_leftUnitor I χ hτ]
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [Mat_.comp_apply, sumLeftUnitor, permuteIso, permuteMap, singletonTensorIso, sumTensorMap]
  erw [sum₂, Mat_.id_apply_self]
  simp
  rfl

private theorem single_right (X : W) :
    (ρ_ ((K).obj X)).hom = (K).obj X ◁ (𝟙 ((K).obj (𝟙_ W))) ≫
      (singletonTensorIso I χ X (𝟙_ W)).hom ≫ (K).map (ρ_ X).hom := by
  rw [monoidal_rightUnitor_eq I χ hτ, monoidal_rightUnitor I χ hτ]
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [Mat_.comp_apply, sumRightUnitor, permuteIso, permuteMap, singletonTensorIso, sumTensorMap]
  erw [sum₂, Mat_.id_apply_self]
  simp

/-- The singleton word inclusion with its explicit tensor and unit comparisons. -/
noncomputable def singletonMonoidal (H : (Fintype.card A : k) * τ^2 = 1) :
    letI := monoidal I χ H
    letI := additiveMonoidalCategory I χ H
    (K).Monoidal := by
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨H⟩
  exact (⟨Iso.refl _, singletonTensorIso I χ, (fun f Z => whisker_single_left I χ f Z),
    (fun Z f => whisker_single_right I χ Z f), single_assoc I χ,
    single_left I χ, single_right I χ⟩ : (K).CoreMonoidal).toMonoidal

noncomputable local instance : (K).Monoidal := singletonMonoidal I χ hτ

/-- The tensor comparison is the index identification exhibited above. -/
theorem singleton_μ (X Y : W) :
    Functor.LaxMonoidal.μ (K) X Y = (singletonTensorIso I χ X Y).hom := rfl

/-- The inverse tensor comparison duplicates the singleton summand index. -/
theorem singleton_δ (X Y : W) :
    Functor.OplaxMonoidal.δ (K) X Y = (singletonTensorIso I χ X Y).inv := rfl

/-- The chosen r06 singleton cap is the embedded cap, with its tensor comparison. -/
theorem singleton_cap {X Y : W} (P : ExactPairing X Y) :
    (singletonSumPairing I χ hτ X Y P).evaluation' =
      Functor.LaxMonoidal.μ (K) Y X ≫ (K).map P.evaluation' ≫ Functor.OplaxMonoidal.η (K) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  rw [singleton_μ, show Functor.OplaxMonoidal.η (K) = 𝟙 _ from rfl]
  simp [singletonSumPairing, finiteSumExactPairing, sumCap, Mat_.comp_apply, singletonTensorIso]

/-- The r06 singleton cup has the corresponding inverse comparison. -/
theorem singleton_cup {X Y : W} (P : ExactPairing X Y) :
    (singletonSumPairing I χ hτ X Y P).coevaluation' =
      Functor.LaxMonoidal.ε (K) ≫ (K).map P.coevaluation' ≫ Functor.OplaxMonoidal.δ (K) X Y := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟨⟩,⟨⟩⟩
  rw [singleton_δ, show Functor.LaxMonoidal.ε (K) = 𝟙 _ from rfl]
  simp [singletonSumPairing, finiteSumExactPairing, sumCup, Mat_.comp_apply, singletonTensorIso]

/-- The singleton pairing satisfies the cap condition for transporting double mates. -/
theorem singleton_capOver {X Y : W} (P : ExactPairing X Y) :
    Pivotal.CapOver (K) P (singletonSumPairing I χ hτ X Y P) (Iso.refl _) (Iso.refl _) := by
  unfold Pivotal.CapOver
  simpa using singleton_cap I χ P

end TYSemigroups.Diagram.ErasedWord
