import TYSemigroups.AdditiveDiagramTensor

/-! Associativity of juxtaposition on formal sums permutes the three
summand indices and identifies the two bracketings of their boundary words. -/

open CategoryTheory
namespace TYSemigroups.Diagram

variable {C : Type*} [Category C] [Preadditive C]

/-- Embed the ith summand into a formal finite sum. -/
noncomputable def sumIn (M : Mat_ C) (i : M.ι) : (Mat_.embedding C).obj (M.X i) ⟶ M := by
  classical
  exact fun _ j => if h : i = j then eqToHom (congrArg M.X h) else 0

/-- A permutation of summands together with a morphism at each matching entry. -/
noncomputable def permuteMap {M N : Mat_ C} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) : M ⟶ N := by
  classical
  exact fun i j => if h : e i = j then a i ≫ eqToHom (congrArg N.X h) else 0

theorem permuteMap_post {M N P : Mat_ C} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) (f : N ⟶ P) (i : M.ι) (j : P.ι) :
    (permuteMap e a ≫ f) i j = a i ≫ f (e i) j := by
  classical
  simp [Mat_.comp_apply, permuteMap, dite_comp]

theorem permuteMap_pre {M N P : Mat_ C} (e : N.ι ≃ P.ι)
    (a : ∀ i, N.X i ⟶ P.X (e i)) (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (f ≫ permuteMap e a) i (e j) = f i j ≫ a j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single j]
  · simp [permuteMap]
  · intro b _ hb
    simp [permuteMap, hb]
  · simp

/-- Reindexing a formal sum by an equivalence gives a genuine isomorphism. -/
noncomputable def permuteIso {M N : Mat_ C} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ≅ N.X (e i)) : M ≅ N where
  hom := permuteMap e (fun i => (a i).hom)
  inv := permuteMap e.symm (fun j => eqToHom (congrArg N.X (e.apply_symm_apply j).symm) ≫ (a (e.symm j)).inv)
  hom_inv_id := by
    classical
    apply Mat_.hom_ext
    intro i j
    rw [permuteMap_post, Mat_.id_apply]
    simp only [permuteMap, Equiv.symm_apply_apply]
    split_ifs with h
    · subst j; simp
    · simp
  inv_hom_id := by
    classical
    apply Mat_.hom_ext
    intro i j
    rw [permuteMap_post, Mat_.id_apply]
    simp only [permuteMap, Equiv.apply_symm_apply]
    split_ifs with h
    · subst j; simp
    · simp

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

def wordAssocObj (U V W : Object R) :
    (Object.mk (R := R) ((U.word.append V.word).append W.word)) =
    (Object.mk (R := R) (U.word.append (V.word.append W.word))) :=
  congrArg Object.mk (Word.append_assoc ..)

/-- The associativity isomorphism on three finite sums of diagram words. -/
noncomputable def sumAssociator (L M N : DiagramSum R) :
    sumTensorObj R (sumTensorObj R L M) N ≅ sumTensorObj R L (sumTensorObj R M N) :=
  permuteIso (Equiv.prodAssoc _ _ _) (fun i => eqToIso (wordAssocObj R (L.X i.1.1) (M.X i.1.2) (N.X i.2)))

end TYSemigroups.Diagram
