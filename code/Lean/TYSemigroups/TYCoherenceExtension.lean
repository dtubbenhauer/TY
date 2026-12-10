import TYSemigroups.PivotalResolution
import TYSemigroups.SemigroupalUnit
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! # Checking monoidal coherence on a resolving family

A natural invertible tensor comparison on an additive functor satisfies
the associativity square if it does on resolving triples. The proof tests
the two paths after tensor products of three summand inclusions. -/
open CategoryTheory CategoryTheory.MonoidalCategory

namespace TYSemigroups.TYChannels.Coherence

universe i
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive C] [Preadditive D] [MonoidalPreadditive D]
  {L : Type*} {S : L → C} (R : ∀ X, Pivotal.Resolution.{i} S X)
  (F : C ⥤ D) [F.Additive]
  (μ : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))

/-- The two paths around the tensor comparison's associativity diagram. -/
def AssocAt (X Y Z : C) : Prop :=
  (μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
      F.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom

variable (nat : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
  (F.map f ⊗ F.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ F.map (f ⊗ g))

omit [Preadditive C] [Preadditive D] [MonoidalPreadditive D] [F.Additive] in
include nat in
private theorem left_path_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((F.map f ⊗ F.map g) ⊗ F.map h) ≫ (μ X' Y').hom ▷ F.obj Z' ≫
      (μ (X' ⊗ Y') Z').hom ≫ F.map (α_ X' Y' Z').hom =
    ((μ X Y).hom ▷ F.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom) ≫
      F.map (f ⊗ (g ⊗ h)) := by
  have first : ((F.map f ⊗ F.map g) ⊗ F.map h) ≫ (μ X' Y').hom ▷ F.obj Z' =
      (μ X Y).hom ▷ F.obj Z ≫ (F.map (f ⊗ g) ⊗ F.map h) := by
    rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, ← tensor_comp, Category.comp_id,
      Category.id_comp, nat]
  rw [reassoc_of% first, reassoc_of% nat, ← F.map_comp, associator_naturality, F.map_comp]
  simp only [Category.assoc]

omit [Preadditive C] [Preadditive D] [MonoidalPreadditive D] [F.Additive] in
include nat in
private theorem right_path_natural {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((F.map f ⊗ F.map g) ⊗ F.map h) ≫ (α_ (F.obj X') (F.obj Y') (F.obj Z')).hom ≫
      F.obj X' ◁ (μ Y' Z').hom ≫ (μ X' (Y' ⊗ Z')).hom =
    ((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ (μ Y Z).hom ≫
      (μ X (Y ⊗ Z)).hom) ≫ F.map (f ⊗ (g ⊗ h)) := by
  have second : (F.map f ⊗ (F.map g ⊗ F.map h)) ≫ F.obj X' ◁ (μ Y' Z').hom =
      F.obj X ◁ (μ Y Z).hom ≫ (F.map f ⊗ F.map (g ⊗ h)) := by
    rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, ← tensor_comp, Category.comp_id,
      Category.id_comp, nat]
  rw [associator_naturality_assoc, reassoc_of% second, nat]
  simp only [Category.assoc]

include R nat in
/-- All tensor comparison associativity follows from the tests on triples of generators. -/
theorem assoc_of_strands (hs : ∀ a b c, AssocAt F μ (S a) (S b) (S c)) (X Y Z : C) :
    AssocAt F μ X Y Z := by
  unfold AssocAt
  apply Pivotal.Resolution.ext_map (F := (F ⋙ tensorRight (F.obj Y)) ⋙ tensorRight (F.obj Z)) R
  intro i
  let X₀ := S ((R X).root i)
  apply Pivotal.Resolution.ext_map (F := (F ⋙ tensorLeft (F.obj X₀)) ⋙ tensorRight (F.obj Z)) R
  intro j
  let Y₀ := S ((R Y).root j)
  apply Pivotal.Resolution.ext_map (F := F ⋙ tensorLeft (F.obj X₀ ⊗ F.obj Y₀)) R
  intro l
  let f := (R X).incl i
  let g := (R Y).incl j
  let h := (R Z).incl l
  have test := (left_path_natural F μ nat f g h).trans
    ((congrArg (· ≫ F.map (f ⊗ (g ⊗ h))) (hs _ _ _)).trans
      (right_path_natural F μ nat f g h).symm)
  simpa only [tensorHom_def', comp_whiskerRight, Category.assoc, Functor.comp_map,
    tensorRight_map, tensorLeft_map] using test

/-- A strong monoidal comparison with the given tensor components. Its two
unit laws are forced by invertibility and semigroupal coherence. -/
noncomputable def coreMonoidalOfStrands (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (hs : ∀ a b c, AssocAt F μ (S a) (S b) (S c)) : F.CoreMonoidal := by
  let cmp : (Semigroupal.ofMonoidal C).Comparison (Semigroupal.ofMonoidal D) F :=
    { μ := μ, natural := fun f g => (nat f g).symm
      assoc := fun X Y Z => by
        simpa only [Semigroupal.ofMonoidal, tensorHom_id, id_tensorHom] using
          (assoc_of_strands R F μ nat hs X Y Z : AssocAt F μ X Y Z) }
  exact cmp.withUnit e

/-- The constructed comparison has precisely the prescribed tensor isomorphisms. -/
theorem coreMonoidalOfStrands_tensor (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (hs : ∀ a b c, AssocAt F μ (S a) (S b) (S c)) (X Y : C) :
    (coreMonoidalOfStrands R F μ nat e hs).μIso X Y = μ X Y := rfl

/-- A specified unit coupon is the coherent one as soon as its left-unit
square commutes on a single representative of the unit. This supplies both
unit laws everywhere, including on the zero object. -/
theorem coreMonoidalOfStrands_unit (e : 𝟙_ D ≅ F.obj (𝟙_ C))
    (hs : ∀ a b c, AssocAt F μ (S a) (S b) (S c)) {U : C} (u : U ≅ 𝟙_ C)
    (h : (λ_ (F.obj U)).hom = e.hom ▷ F.obj U ≫ (μ (𝟙_ C) U).hom ≫ F.map (λ_ U).hom) :
    (coreMonoidalOfStrands R F μ nat e hs).εIso = e := by
  let H := coreMonoidalOfStrands R F μ nat e hs
  let v : tensorRight (F.obj U) ≅ 𝟭 D :=
    (tensoringRight D).mapIso (F.mapIso u ≪≫ e.symm) ≪≫ rightUnitorNatIso D
  letI := Functor.Faithful.of_iso v.symm
  apply Iso.ext
  apply (tensorRight (F.obj U)).map_injective
  change H.εIso.hom ▷ F.obj U = e.hom ▷ F.obj U
  let test := (μ (𝟙_ C) U).hom ≫ F.map (λ_ U).hom
  apply (cancel_mono test).mp
  exact (H.left_unitality U).symm.trans h

end TYSemigroups.TYChannels.Coherence
