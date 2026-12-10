import Mathlib.CategoryTheory.Equivalence

/-! A semigroupal category and a strong semigroupal functor have the usual
associator and pentagon, with no distinguished unit object. The strong
equivalence carries the underlying equivalence and its tensor comparison. -/
open CategoryTheory
namespace TYSemigroups

structure Semigroupal (C : Type*) [Category C] where
  tensor : C → C → C
  tensorMap : ∀ {W X Y Z : C}, (W ⟶ X) → (Y ⟶ Z) → (tensor W Y ⟶ tensor X Z)
  tensor_id : ∀ X Y, tensorMap (𝟙 X) (𝟙 Y) = 𝟙 _
  tensor_comp : ∀ {U V W X Y Z} (a : U ⟶ V) (b : X ⟶ Y) (c : V ⟶ W) (d : Y ⟶ Z),
    tensorMap (a ≫ c) (b ≫ d) = tensorMap a b ≫ tensorMap c d
  assocIso : ∀ X Y Z, tensor (tensor X Y) Z ≅ tensor X (tensor Y Z)
  assoc_natural : ∀ {X Y Z X' Y' Z'} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    tensorMap (tensorMap f g) h ≫ (assocIso X' Y' Z').hom =
      (assocIso X Y Z).hom ≫ tensorMap f (tensorMap g h)
  pentagon : ∀ W X Y Z,
    tensorMap (assocIso W X Y).hom (𝟙 Z) ≫ (assocIso W (tensor X Y) Z).hom ≫
      tensorMap (𝟙 W) (assocIso X Y Z).hom =
      (assocIso (tensor W X) Y Z).hom ≫ (assocIso W X (tensor Y Z)).hom

structure Semigroupal.Comparison {C D : Type*} [Category C] [Category D]
    (P : Semigroupal C) (Q : Semigroupal D) (E : C ⥤ D) where
  μ : ∀ U V, Q.tensor (E.obj U) (E.obj V) ≅ E.obj (P.tensor U V)
  natural : ∀ {U V U' V'} (f : U ⟶ U') (g : V ⟶ V'),
    (μ U V).hom ≫ E.map (P.tensorMap f g) = Q.tensorMap (E.map f) (E.map g) ≫ (μ U' V').hom
  assoc : ∀ U V W,
    Q.tensorMap (μ U V).hom (𝟙 (E.obj W)) ≫ (μ (P.tensor U V) W).hom ≫ E.map (P.assocIso U V W).hom =
    (Q.assocIso (E.obj U) (E.obj V) (E.obj W)).hom ≫ Q.tensorMap (𝟙 (E.obj U)) (μ V W).hom ≫
      (μ U (P.tensor V W)).hom

/-- A strong semigroupal equivalence: its comparison is invertible on every
pair of objects, and its underlying functor is an equivalence. -/
structure Semigroupal.Equivalence {C D : Type*} [Category C] [Category D]
    (P : Semigroupal C) (Q : Semigroupal D) where
  underlying : C ≌ D
  comparison : P.Comparison Q underlying.functor

end TYSemigroups
