import TYSemigroups.Semigroupal
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Changing the chosen objects of a strong semigroupal functor
This is used to realize a black word as its actual boundary, retaining the
fusion comb as the component of the change of realization. -/
open CategoryTheory
namespace TYSemigroups.Semigroupal
variable {C D : Type*} [Category C] [Category D]
variable {P : Semigroupal C} {Q : Semigroupal D} {F : C ⥤ D}
variable (c : P.Comparison Q F) (X : C → D) (e : ∀ U, F.obj U ≅ X U)

private def paired {A B A' B' : D} (f : A ≅ A') (g : B ≅ B') : Q.tensor A B ≅ Q.tensor A' B' where
  hom := Q.tensorMap f.hom g.hom
  inv := Q.tensorMap f.inv g.inv
  hom_inv_id := by rw [← Q.tensor_comp]; simp [Q.tensor_id]
  inv_hom_id := by rw [← Q.tensor_comp]; simp [Q.tensor_id]

def Comparison.copyTensor (U V : C) : Q.tensor (X U) (X V) ≅ X (P.tensor U V) :=
  (paired (Q:=Q) (e U) (e V)).symm ≪≫ c.μ U V ≪≫ e (P.tensor U V)

private theorem copy_natural {U V U' V' : C} (f : U ⟶ U') (g : V ⟶ V') :
    (c.copyTensor X e U V).hom ≫ (F.copyObj X e).map (P.tensorMap f g) =
      Q.tensorMap ((F.copyObj X e).map f) ((F.copyObj X e).map g) ≫ (c.copyTensor X e U' V').hom := by
  simp only [Comparison.copyTensor, paired, Functor.copyObj, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, c.natural, Q.tensor_comp]
  rw [← Category.assoc (Q.tensorMap (e U').hom (e V').hom), ← Q.tensor_comp]
  simp [Q.tensor_id,reassoc_of% c.natural]

private theorem copy_assoc (U V W : C) :
    Q.tensorMap (c.copyTensor X e U V).hom (𝟙 (X W)) ≫ (c.copyTensor X e (P.tensor U V) W).hom ≫
      (F.copyObj X e).map (P.assocIso U V W).hom =
      (Q.assocIso (X U) (X V) (X W)).hom ≫ Q.tensorMap (𝟙 (X U)) (c.copyTensor X e V W).hom ≫
        (c.copyTensor X e U (P.tensor V W)).hom := by
  simp only [Comparison.copyTensor,paired,Functor.copyObj,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc]
  have hl := Q.tensor_comp (Q.tensorMap (e U).inv (e V).inv) (e W).inv
    ((c.μ U V).hom) (𝟙 (F.obj W))
  have hr := Q.tensor_comp (e U).inv (Q.tensorMap (e V).inv (e W).inv)
    (𝟙 (F.obj U)) ((c.μ V W).hom)
  rw [← Category.assoc (Q.tensorMap _ _), ← Q.tensor_comp, ← Category.assoc (Q.tensorMap (𝟙 (X U)) _) (Q.tensorMap (e U).inv _), ← Q.tensor_comp]
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  simp only [Category.comp_id] at hl hr
  rw [hl,hr]
  simp only [Category.assoc]
  rw [reassoc_of% c.assoc, reassoc_of% Q.assoc_natural]

/-- The strong comparison with the object assignment replaced by an
isomorphic one. The isomorphism of functors preserves the comparison. -/
def Comparison.copyObj : P.Comparison Q (F.copyObj X e) where
  «μ» := c.copyTensor X e
  natural := copy_natural c X e
  assoc := copy_assoc c X e

end TYSemigroups.Semigroupal
