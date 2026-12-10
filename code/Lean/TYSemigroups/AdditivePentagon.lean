import TYSemigroups.AdditiveAssociator

/-! The source pentagon for formal sums. Each arrow reindexes summands and
identifies their boundary words. Both paths perform the same reindexing. -/
open CategoryTheory
namespace TYSemigroups.Diagram

variable {C : Type*} [Category C] [Preadditive C]

noncomputable def relabel {M N : Mat_ C} (e : M.ι ≃ N.ι) (h : ∀ i, M.X i = N.X (e i)) : M ⟶ N :=
  permuteMap e fun i => eqToHom (h i)

theorem relabel_comp {M N P : Mat_ C} (e : M.ι ≃ N.ι) (f : N.ι ≃ P.ι)
    (h : ∀ i, M.X i = N.X (e i)) (j : ∀ i, N.X i = P.X (f i)) :
    relabel e h ≫ relabel f j = relabel (e.trans f) (fun i => (h i).trans (j (e i))) := by
  classical
  apply Mat_.hom_ext
  intro i l
  rw [relabel, permuteMap_post]
  by_cases a : f (e i) = l
  · subst l; simp [relabel, permuteMap]
  · simp [relabel, permuteMap, a]

theorem relabel_id (M : Mat_ C) : relabel (Equiv.refl M.ι) (fun _ => rfl) = 𝟙 M := by
  classical
  apply Mat_.hom_ext
  intro i j
  by_cases h : i = j
  · subst j; simp [relabel, permuteMap]
  · simp [relabel, permuteMap, Mat_.id_apply, h]

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private theorem tensorEqToHom {U V X Y : Object R} (h : U = V) (j : X = Y) :
    tensorQ R (eqToHom h) (eqToHom j) =
      (eqToHom (congrArg₂ (fun (u v : Object R) => Object.mk (R := R) (u.word.append v.word)) h j) :
        Object.mk _ ⟶ Object.mk _) := by
  subst V Y
  change tensorQ R (ofRaw R (Raw.id _)) (ofRaw R (Raw.id _)) = ofRaw R (Raw.id _)
  rw [tensorQ_ofRaw]
  exact law_eq R (.tensor_id _ _)

/-- Tensor two permutations of the summands with their boundary identifications. -/
theorem sumTensor_relabel {M M' N N' : DiagramSum R} (e : M.ι ≃ M'.ι) (f : N.ι ≃ N'.ι)
    (h : ∀ i, M.X i = M'.X (e i)) (j : ∀ i, N.X i = N'.X (f i)) :
    sumTensorMap R (relabel e h) (relabel f j) = relabel (M := sumTensorObj R M N) (N := sumTensorObj R M' N') (e.prodCongr f)
      (fun i => congrArg₂ (fun (u v : Object R) => Object.mk (R := R) (u.word.append v.word))
        (h i.1) (j i.2)) := by
  classical
  apply Mat_.hom_ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  by_cases hc : e a = c <;> by_cases hd : f b = d
  · subst c d
    simp only [sumTensorMap, relabel, permuteMap]
    split_ifs <;> simp_all
    · exact tensorEqToHom R (h a) (j b)
    · contradiction
  · subst c
    simp only [sumTensorMap, relabel, permuteMap]
    split_ifs <;> simp_all
    exact False.elim (hd (congrArg Prod.snd (by assumption :
      (e.prodCongr f) (a,b) = (e a,d))))
  · subst d
    simp only [sumTensorMap, relabel, permuteMap]
    split_ifs <;> simp_all
    exact False.elim (hc (congrArg Prod.fst (by assumption :
      (e.prodCongr f) (a,b) = (c,f b))))
  · simp only [sumTensorMap, relabel, permuteMap]
    split_ifs <;> simp_all
    exact False.elim (hc (congrArg Prod.fst (by assumption :
      (e.prodCongr f) (a,b) = (c,d))))

theorem sumAssociator_relabel (M N P : DiagramSum R) :
    (sumAssociator R M N P).hom = relabel (M := sumTensorObj R (sumTensorObj R M N) P)
      (N := sumTensorObj R M (sumTensorObj R N P)) (Equiv.prodAssoc _ _ _)
      (fun i => wordAssocObj R (M.X i.1.1) (N.X i.1.2) (P.X i.2)) := rfl

/-- Associativity coherence for the tensor on the additive completion. -/
theorem sumAssociator_pentagon (W X Y Z : DiagramSum R) :
    sumTensorMap R (sumAssociator R W X Y).hom (𝟙 Z) ≫
        (sumAssociator R W (sumTensorObj R X Y) Z).hom ≫
        sumTensorMap R (𝟙 W) (sumAssociator R X Y Z).hom =
      (sumAssociator R (sumTensorObj R W X) Y Z).hom ≫
        (sumAssociator R W X (sumTensorObj R Y Z)).hom := by
  simp only [sumAssociator_relabel, ← relabel_id W, ← relabel_id Z, sumTensor_relabel, relabel_comp]
  rfl

end TYSemigroups.Diagram
