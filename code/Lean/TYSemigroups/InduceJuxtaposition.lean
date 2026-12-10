import Mathlib.CategoryTheory.Monoidal.Transport

/-! Induce coherence along a fully faithful interpretation while retaining a
specified tensor bifunctor and a specified unit on the source. -/
open CategoryTheory
open scoped MonoidalCategory
namespace TYSemigroups

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Full] [F.Faithful]
    (T : C → C → C)
    (map₂ : ∀ {U V X Y : C}, (U ⟶ X) → (V ⟶ Y) → (T U V ⟶ T X Y))
    (unit : C) (ε : 𝟙_ D ≅ F.obj unit)
    (μ : ∀ U V, F.obj U ⊗ F.obj V ≅ F.obj (T U V))

noncomputable def juxtapositionStruct : MonoidalCategoryStruct C where
  tensorObj := T
  tensorHom f g := map₂ f g
  whiskerLeft X _ _ f := map₂ (𝟙 X) f
  whiskerRight f Y := map₂ f (𝟙 Y)
  tensorUnit := unit
  associator U V W := F.preimageIso
    (((μ (T U V) W).symm ≪≫ ((μ U V).symm ⊗ Iso.refl (F.obj W))) ≪≫
     α_ (F.obj U) (F.obj V) (F.obj W) ≪≫ ((Iso.refl (F.obj U) ⊗ μ V W) ≪≫ μ U (T V W)))
  leftUnitor U := F.preimageIso (((μ unit U).symm ≪≫ (ε.symm ⊗ Iso.refl (F.obj U))) ≪≫ λ_ (F.obj U))
  rightUnitor U := F.preimageIso (((μ U unit).symm ≪≫ (Iso.refl (F.obj U) ⊗ ε.symm)) ≪≫ ρ_ (F.obj U))

variable (nat : ∀ {U V X Y : C} (f : U ⟶ X) (g : V ⟶ Y),
    (μ U V).hom ≫ F.map (map₂ f g) = (F.map f ⊗ F.map g) ≫ (μ X Y).hom)

noncomputable def juxtapositionData :
    letI := juxtapositionStruct F T map₂ unit ε μ
    Monoidal.InducingFunctorData F := by
  letI := juxtapositionStruct F T map₂ unit ε μ
  have h {U V X Y} (f : U ⟶ X) (g : V ⟶ Y) :
      F.map (map₂ f g) = (μ U V).inv ≫ (F.map f ⊗ F.map g) ≫ (μ X Y).hom := by
    rw [← nat f g, Iso.inv_hom_id_assoc]
  exact {
    μIso := μ
    εIso := ε
    tensorHom_eq := h
    whiskerLeft_eq := fun X _ _ g => by simpa using h (𝟙 X) g
    whiskerRight_eq := fun f Y => by simpa using h f (𝟙 Y)
    associator_eq := fun _ _ _ => F.map_preimage _
    leftUnitor_eq := fun _ => F.map_preimage _
    rightUnitor_eq := fun _ => F.map_preimage _ }

noncomputable def juxtapositionMonoidalCategory : MonoidalCategory C := by
  letI := juxtapositionStruct F T map₂ unit ε μ
  exact Monoidal.induced F (juxtapositionData F T map₂ unit ε μ nat)

noncomputable def juxtapositionFunctorMonoidal :
    letI := juxtapositionMonoidalCategory F T map₂ unit ε μ nat
    F.Monoidal := by
  letI := juxtapositionStruct F T map₂ unit ε μ
  let J := juxtapositionData F T map₂ unit ε μ nat
  letI := Monoidal.induced F J
  exact (Monoidal.fromInducedCoreMonoidal F J).toMonoidal

end TYSemigroups
