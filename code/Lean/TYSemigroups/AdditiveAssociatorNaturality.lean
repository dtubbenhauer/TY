import TYSemigroups.AdditiveAssociator

open CategoryTheory
namespace TYSemigroups.Diagram
variable {C : Type*} [Category C] [Preadditive C]

theorem permute_naturality {M N P Q : Mat_ C} {e : M.ι ≃ N.ι} {s : P.ι ≃ Q.ι}
    (a : ∀ i, M.X i ⟶ N.X (e i)) (b : ∀ i, P.X i ⟶ Q.X (s i))
    (u : M ⟶ P) (v : N ⟶ Q)
    (h : ∀ i j, a i ≫ v (e i) (s j) = u i j ≫ b j) :
    permuteMap e a ≫ v = u ≫ permuteMap s b := by
  apply Mat_.hom_ext
  intro i k
  obtain ⟨j,rfl⟩ := s.surjective k
  rw [permuteMap_post, permuteMap_pre, h]

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)
private theorem castQ_conjugate {X Y X' Y' : Word S}
    (hx : X = X') (hy : Y = Y') (f : Hom R X Y) :
    (eqToHom (congrArg (Object.mk (R := R)) hx) ≫ (castQ hx hy f : Object.mk X' ⟶ Object.mk Y')) =
      (f : Object.mk X ⟶ Object.mk Y) ≫ eqToHom (congrArg (Object.mk (R := R)) hy) := by
  subst X' Y'
  simp [castQ]

theorem wordAssoc_natural {U V W X Y Z : Object R} (f : U ⟶ X) (g : V ⟶ Y) (h : W ⟶ Z) :
    eqToHom (wordAssocObj R U V W) ≫
      (tensorQ R f (tensorQ R g h) : Object.mk _ ⟶ Object.mk _) =
    (tensorQ R (tensorQ R f g) h : Object.mk _ ⟶ Object.mk _) ≫
      eqToHom (wordAssocObj R X Y Z) := by
  have H := castQ_conjugate R (Word.append_assoc U.word V.word W.word)
    (Word.append_assoc X.word Y.word Z.word) (tensorQ R (tensorQ R f g) h)
  rw [tensorQ_assoc (R := R) f g h] at H
  exact H

theorem sumAssociator_natural {L M N L' M' N' : DiagramSum R}
    (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N') :
    (sumAssociator R L M N).hom ≫ sumTensorMap R f (sumTensorMap R g h) =
      sumTensorMap R (sumTensorMap R f g) h ≫ (sumAssociator R L' M' N').hom := by
  exact permute_naturality (M := sumTensorObj R (sumTensorObj R L M) N)
    (N := sumTensorObj R L (sumTensorObj R M N))
    (P := sumTensorObj R (sumTensorObj R L' M') N')
    (Q := sumTensorObj R L' (sumTensorObj R M' N')) (e := Equiv.prodAssoc L.ι M.ι N.ι)
    (s := Equiv.prodAssoc L'.ι M'.ι N'.ι)
    (fun v => eqToHom (wordAssocObj R (L.X v.1.1) (M.X v.1.2) (N.X v.2)))
    (fun v => eqToHom (wordAssocObj R (L'.X v.1.1) (M'.X v.1.2) (N'.X v.2)))
    (sumTensorMap R (sumTensorMap R f g) h) (sumTensorMap R f (sumTensorMap R g h))
    (fun v w => wordAssoc_natural R (f v.1.1 w.1.1) (g v.1.2 w.1.2) (h v.2 w.2))

end TYSemigroups.Diagram
