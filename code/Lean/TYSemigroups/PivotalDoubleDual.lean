import TYSemigroups.DoubleMateComparison
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! The strong monoidal double dual determined by the chosen cups and caps.
The comparison is the twice-bent identity between the nested pairings and
the chosen pairings of the tensor object. Its coherence follows by sliding
both caps across the tensor, associator and unitors. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal
open PairedTriple

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Reverse two dual strands using their nested cap and the chosen cap. -/
def singleComparison (X Y : C) : Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ :=
  rightDualIso (nested (chosen X).first (chosen Y).first) (chosen (X ⊗ Y)).first

/-- The twice-bent identity comparing the two tensor choices. -/
def tensorComparison (X Y : C) : (doubleDual C).obj X ⊗ (doubleDual C).obj Y ≅
    (doubleDual C).obj (X ⊗ Y) :=
  mapIso ((chosen X).tensor (chosen Y)) (chosen (X ⊗ Y)) (Iso.refl _)

/-- The twice-bent identity for the two possible pairings at the unit. -/
def unitComparison (C : Type*) [Category C] [MonoidalCategory C] [RightRigidCategory C] :
    𝟙_ C ≅ (doubleDual C).obj (𝟙_ C) :=
  mapIso (unit C) (chosen (𝟙_ C)) (Iso.refl _)

theorem tensorComparison_hom (X Y : C) :
    (tensorComparison X Y).hom =
      (singleComparison (Yᘁ) (Xᘁ)).hom ≫ ((singleComparison X Y).inv)ᘁ := by
  let p := (chosen (X ⊗ Y)).second
  let q := (chosen (Yᘁ ⊗ Xᘁ)).first
  let r := nested (chosen Y).second (chosen X).second
  let f := (singleComparison X Y).inv
  change mate p r f = mate q r (𝟙 _) ≫ mate p q f
  rw [← mate_comp, Category.comp_id]

theorem map_chosen {X Y : C} (f : X ⟶ Y) :
    (doubleDual C).map f = PairedTriple.map (chosen X) (chosen Y) f := rfl

private theorem natural_tensor {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V) :
    ((doubleDual C).map f ⊗ (doubleDual C).map g) ≫ (tensorComparison Y V).hom =
      (tensorComparison X U).hom ≫ (doubleDual C).map (f ⊗ g) := by
  simp only [map_chosen, tensorComparison, mapIso, Iso.refl_hom, ← map_tensor, ← map_comp,
    Category.comp_id, Category.id_comp]

/-- The strong monoidal structure constructed from the exact pairings. -/
def coreMonoidal (C : Type*) [Category C] [MonoidalCategory C] [RightRigidCategory C] :
    (doubleDual C).CoreMonoidal where
  εIso := unitComparison C
  μIso := tensorComparison
  μIso_hom_natural_left f X := by
    simpa only [Functor.map_id, tensorHom_id] using natural_tensor f (𝟙 X)
  μIso_hom_natural_right X f := by
    simpa only [Functor.map_id, id_tensorHom] using natural_tensor (𝟙 X) f
  associativity X Y Z := by
    change map ((chosen X).tensor (chosen Y)) (chosen (X ⊗ Y)) (𝟙 _) ▷ (chosen Z).bidual ≫
        map ((chosen (X ⊗ Y)).tensor (chosen Z)) (chosen ((X ⊗ Y) ⊗ Z)) (𝟙 _) ≫
        map (chosen ((X ⊗ Y) ⊗ Z)) (chosen (X ⊗ (Y ⊗ Z))) (α_ X Y Z).hom =
      (α_ (chosen X).bidual (chosen Y).bidual (chosen Z).bidual).hom ≫
        (chosen X).bidual ◁ map ((chosen Y).tensor (chosen Z)) (chosen (Y ⊗ Z)) (𝟙 _) ≫
        map ((chosen X).tensor (chosen (Y ⊗ Z))) (chosen (X ⊗ (Y ⊗ Z))) (𝟙 _)
    rw [← map_whiskerR, ← map_whiskerL, ← map_associator, ← map_comp, ← map_comp,
      ← map_comp, ← map_comp]
    simp
    congr 1
    monoidal
  left_unitality X := by
    change (λ_ (chosen X).bidual).hom = map (unit C) (chosen (𝟙_ C)) (𝟙 _) ▷ (chosen X).bidual ≫
      map ((chosen (𝟙_ C)).tensor (chosen X)) (chosen (𝟙_ C ⊗ X)) (𝟙 _) ≫ map (chosen (𝟙_ C ⊗ X)) (chosen X) (λ_ X).hom
    rw [← map_leftUnitor, ← map_whiskerR, ← map_comp, ← map_comp]
    simp
    congr 1
    monoidal
  right_unitality X := by
    change (ρ_ (chosen X).bidual).hom = (chosen X).bidual ◁ map (unit C) (chosen (𝟙_ C)) (𝟙 _) ≫
      map ((chosen X).tensor (chosen (𝟙_ C))) (chosen (X ⊗ 𝟙_ C)) (𝟙 _) ≫ map (chosen (X ⊗ 𝟙_ C)) (chosen X) (ρ_ X).hom
    rw [← map_rightUnitor, ← map_whiskerL, ← map_comp, ← map_comp]
    simp
    congr 1
    monoidal

instance doubleDualMonoidal : (doubleDual C).Monoidal := (coreMonoidal C).toMonoidal

@[simp] theorem doubleDual_μ (X Y : C) :
    Functor.LaxMonoidal.μ (doubleDual C) X Y = (tensorComparison X Y).hom := rfl

@[simp] theorem doubleDual_ε :
    Functor.LaxMonoidal.ε (doubleDual C) = (unitComparison C).hom := rfl

/-- All pivotal structures for this choice of duals. -/
abbrev Structure (C : Type*) [Category C] [MonoidalCategory C] [RightRigidCategory C] :=
  {j : 𝟭 C ≅ doubleDual C // NatTrans.IsMonoidal j.hom}

end TYSemigroups.Pivotal
