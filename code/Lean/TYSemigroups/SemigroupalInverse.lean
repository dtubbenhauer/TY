import TYSemigroups.Semigroupal

/-! Inverting a strong semigroupal equivalence without introducing a tensor unit. -/
open CategoryTheory

namespace TYSemigroups.Semigroupal

variable {C D : Type*} [Category C] [Category D]
    {P : Semigroupal C} {Q : Semigroupal D} (E : Equivalence P Q)

local notation "F" => E.underlying.functor
local notation "G" => E.underlying.inverse
local notation "ε" => E.underlying.counitIso
local notation "η" => E.underlying.unitIso
local notation "μ" => E.comparison.μ

private def tensorIso (T : Semigroupal D) {X Y X' Y' : D} (a : X ≅ X') (b : Y ≅ Y') :
    T.tensor X Y ≅ T.tensor X' Y' where
  hom := T.tensorMap a.hom b.hom
  inv := T.tensorMap a.inv b.inv
  hom_inv_id := by rw [← T.tensor_comp]; simp [T.tensor_id]
  inv_hom_id := by rw [← T.tensor_comp]; simp [T.tensor_id]

/-- Tensor comparison on the inverse, obtained by lifting the forward
comparison and the counits through the fully faithful forward functor. -/
noncomputable def Equivalence.inverseTensorIso (X Y : D) :
    P.tensor ((G).obj X) ((G).obj Y) ≅ (G).obj (Q.tensor X Y) :=
  (F).preimageIso ((μ ((G).obj X) ((G).obj Y)).symm ≪≫ tensorIso Q ((ε).app X) ((ε).app Y) ≪≫
    ((ε).app (Q.tensor X Y)).symm)

local notation "ν" => E.inverseTensorIso

/-- The counit carries the two tensor comparisons to the tensor of counits. -/
@[reassoc] theorem Equivalence.counit_tensor (X Y : D) :
    (μ ((G).obj X) ((G).obj Y)).hom ≫ (F).map (ν X Y).hom ≫ (ε).hom.app (Q.tensor X Y) =
      Q.tensorMap ((ε).hom.app X) ((ε).hom.app Y) := by
  simp [Equivalence.inverseTensorIso, tensorIso]

private def mate {U : C} {X : D} (f : U ⟶ (G).obj X) : (F).obj U ⟶ X :=
  (F).map f ≫ (ε).hom.app X

private theorem mate_injective {U : C} {X : D} : Function.Injective (mate E (U := U) (X := X)) :=
  fun {_ _} h => (F).map_injective ((cancel_mono ((ε).hom.app X)).mp h)

private theorem mate_post {U : C} {X Y : D} (f : U ⟶ (G).obj X) (g : X ⟶ Y) :
    mate E (f ≫ (G).map g) = mate E f ≫ g := by
  simp only [mate, Functor.map_comp, Category.assoc]
  exact congrArg (fun z => (F).map f ≫ z) ((ε).hom.naturality g)

private theorem mate_pre {U V : C} {X : D} (f : U ⟶ V) (g : V ⟶ (G).obj X) :
    mate E (f ≫ g) = (F).map f ≫ mate E g := by simp [mate]

private theorem mate_tensor {U V : C} {X Y : D} (f : U ⟶ (G).obj X) (g : V ⟶ (G).obj Y) :
    (μ U V).hom ≫ mate E (P.tensorMap f g ≫ (ν X Y).hom) =
      Q.tensorMap (mate E f) (mate E g) := by
  simp only [mate, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, E.comparison.natural]
  simp only [Category.assoc, E.counit_tensor]
  rw [Q.tensor_comp]

/-- The unit of the underlying equivalence also respects the two tensorators. -/
theorem Equivalence.unit_tensor (U V : C) :
    P.tensorMap ((η).hom.app U) ((η).hom.app V) ≫ (ν ((F).obj U) ((F).obj V)).hom ≫
      (G).map (μ U V).hom = (η).hom.app (P.tensor U V) := by
  apply mate_injective E
  apply (cancel_epi (μ U V).hom).mp
  rw [← Category.assoc, mate_post, ← Category.assoc, mate_tensor]
  simp [mate, Q.tensor_id]

private theorem inverse_natural {X Y X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (ν X Y).hom ≫ (G).map (Q.tensorMap f g) =
      P.tensorMap ((G).map f) ((G).map g) ≫ (ν X' Y').hom := by
  apply mate_injective E
  apply (cancel_epi (μ ((G).obj X) ((G).obj Y)).hom).mp
  rw [mate_post, ← Category.assoc, mate_tensor]
  change (_ ≫ (F).map _ ≫ _) ≫ _ = _
  rw [E.counit_tensor, ← Q.tensor_comp]
  congr 1 <;> exact ((ε).hom.naturality _).symm

private theorem inverse_assoc (X Y Z : D) :
    P.tensorMap (ν X Y).hom (𝟙 ((G).obj Z)) ≫ (ν (Q.tensor X Y) Z).hom ≫
      (G).map (Q.assocIso X Y Z).hom =
    (P.assocIso ((G).obj X) ((G).obj Y) ((G).obj Z)).hom ≫
      P.tensorMap (𝟙 ((G).obj X)) (ν Y Z).hom ≫ (ν X (Q.tensor Y Z)).hom := by
  apply mate_injective E
  apply (cancel_epi (μ (P.tensor ((G).obj X) ((G).obj Y)) ((G).obj Z)).hom).mp
  let i := tensorIso Q (μ ((G).obj X) ((G).obj Y)) (Iso.refl ((F).obj ((G).obj Z)))
  apply (cancel_epi i.hom).mp
  change Q.tensorMap _ (𝟙 _) ≫ _ = Q.tensorMap _ (𝟙 _) ≫ _
  rw [← Category.assoc (P.tensorMap _ _), mate_post, mate_pre E (P.assocIso _ _ _).hom]
  rw [reassoc_of% mate_tensor E, ← Category.assoc (Q.tensorMap _ _), ← Q.tensor_comp]
  change Q.tensorMap ((μ _ _).hom ≫ (F).map _ ≫ _) (𝟙 _ ≫ (F).map (𝟙 _) ≫ _) ≫ _ = _
  rw [E.counit_tensor]
  simp only [Functor.map_id, Category.id_comp]
  rw [reassoc_of% E.comparison.assoc, mate_tensor]
  rw [← Q.tensor_comp]
  change _ = _ ≫ Q.tensorMap (𝟙 _ ≫ (F).map (𝟙 _) ≫ _) ((μ _ _).hom ≫ (F).map _ ≫ _)
  rw [E.counit_tensor]
  simp only [Functor.map_id, Category.id_comp]
  exact Q.assoc_natural _ _ _

/-- The quasi-inverse of a strong semigroupal equivalence carries a derived
strong comparison, with no unit object required on either category. -/
noncomputable def Equivalence.inverseComparison : Q.Comparison P (G) where
  «μ» := ν
  natural := inverse_natural E
  assoc := inverse_assoc E

end TYSemigroups.Semigroupal
