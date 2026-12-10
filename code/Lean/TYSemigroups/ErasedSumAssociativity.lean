import TYSemigroups.ErasedSumComparison
import TYSemigroups.TreeBasisEquivalence
import TYSemigroups.AppendContractCoherence

/-! Associativity for the representative comparison on matrices of reduced words.
The source reassociator permutes the indices of three formal sums and identifies
the two parenthesizations of concatenation. -/
open CategoryTheory
namespace TYSemigroups.Diagram

section Sparse
variable {C : Type*} [Category C] [Preadditive C]

private theorem permAt {M N : Mat_ C} (e : M.ι ≃ N.ι) (a : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    permuteMap e a i (e i) = a i := by classical simp [permuteMap]

private theorem permOff {M N : Mat_ C} (e : M.ι ≃ N.ι) (a : ∀ i, M.X i ⟶ N.X (e i)) (i j)
    (h : e i ≠ j) : permuteMap e a i j = 0 := by classical simp [permuteMap,h]

private theorem permComp {M N P : Mat_ C} (e : M.ι ≃ N.ι) (f : N.ι ≃ P.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) (b : ∀ i, N.X i ⟶ P.X (f i)) :
    permuteMap e a ≫ permuteMap f b = permuteMap (e.trans f) (fun i => a i ≫ b (e i)) := by
  apply Mat_.hom_ext
  intro i j
  rw [permuteMap_post]
  by_cases h : f (e i) = j
  · subst j
    rw [permAt]; exact (permAt (M := M) (N := P) (e.trans f) (fun t => a t ≫ b (e t)) i).symm
  · rw [permOff f b _ _ h, permOff (e.trans f) _ _ _ h, Limits.comp_zero]

private theorem permId (M : Mat_ C) :
    𝟙 M = permuteMap (Equiv.refl M.ι) (fun i => 𝟙 (M.X i)) := by
  classical
  apply Mat_.hom_ext
  intro i j
  by_cases h : i = j
  · subst j; simp [permuteMap]
  · simp [permuteMap, Mat_.id_apply, h]
end Sparse

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ

private theorem permTensor {M M' N N' : DiagramSum D} (e : M.ι ≃ M'.ι) (f : N.ι ≃ N'.ι)
    (a : ∀ i, M.X i ⟶ M'.X (e i)) (b : ∀ i, N.X i ⟶ N'.X (f i)) :
    sumTensorMap D (permuteMap e a) (permuteMap f b) =
    permuteMap (M := sumTensorObj D M N) (N := sumTensorObj D M' N') (e.prodCongr f)
      (fun i => tensorQ D (a i.1) (b i.2)) := by
  apply Mat_.hom_ext
  rintro ⟨i,j⟩ ⟨i',j'⟩
  change tensorQ D (permuteMap e a i i') (permuteMap f b j j') = _
  by_cases hi : e i = i'
  · subst i'
    by_cases hj : f j = j'
    · subst j'
      rw [permAt, permAt]
      exact (permAt (M := sumTensorObj D M N) (N := sumTensorObj D M' N') (e.prodCongr f) (fun q => tensorQ D (a q.1) (b q.2)) (i,j)).symm
    · rw [permOff f b _ _ hj, map_zero]
      exact (permOff (M := sumTensorObj D M N) (N := sumTensorObj D M' N') (e.prodCongr f) _ (i,j) (e i,j') (fun h => hj (congrArg Prod.snd h))).symm
  · rw [permOff e a _ _ hi, map_zero, LinearMap.zero_apply]
    exact (permOff (M := sumTensorObj D M N) (N := sumTensorObj D M' N') (e.prodCongr f) _ (i,j) (i',j') (fun h => hi (congrArg Prod.fst h))).symm

namespace ErasedWord

local notation "Φ" => sumToPositive (I := I) (χ := χ) (τ := τ)

/-- Permute summands and reassociate the concatenation of the actual reduced lists. -/
noncomputable def sumAssociator {I : GroupIdeal A S} (R : Relations I k) (L M N : Mat_ (Object R)) :
    sumTensorObj R (sumTensorObj R L M) N ≅ sumTensorObj R L (sumTensorObj R M N) :=
  permuteIso (Equiv.prodAssoc _ _ _)
    (fun i => eqToIso (congrArg (Object.mk (R := R))
      (List.append_assoc (L.X i.1.1).word (M.X i.1.2).word (N.X i.2).word)))

private theorem mapPerm {M N : Mat_ (Object D)} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) :
    (Φ).map (permuteMap e a) =
      permuteMap (M := (Φ).obj M) (N := (Φ).obj N) e (fun i => (toPositive D).map (a i)) := by
  apply Mat_.hom_ext
  intro i j
  change (toPositive D).map (permuteMap e a i j) = _
  by_cases h : e i = j
  · subst j
    rw [permAt]; exact (permAt e _ i).symm
  · rw [permOff e a i j h, Functor.map_zero]; exact (permOff e _ i j h).symm

private theorem contractionPerm (L M : Mat_ (Object D)) :
    (sumAppendContract I χ τ L M).hom =
      permuteMap (M := Diagram.sumTensorObj D ((Φ).obj L) ((Φ).obj M))
        (N := (Φ).obj (sumTensorObj D L M)) (Equiv.refl (L.ι × M.ι))
        (fun a => (appendContract D (L.X a.1).word (M.X a.2).word).hom) := rfl

private theorem positiveAssocPerm (L M N : DiagramSum D) :
    (Diagram.sumAssociator D L M N).hom =
      permuteMap (M := Diagram.sumTensorObj D (Diagram.sumTensorObj D L M) N)
        (N := Diagram.sumTensorObj D L (Diagram.sumTensorObj D M N)) (Equiv.prodAssoc _ _ _)
        (fun i => eqToHom (wordAssocObj D (L.X i.1.1) (M.X i.1.2) (N.X i.2))) := rfl

private theorem erasedAssocPerm (L M N : Mat_ (Object D)) :
    (sumAssociator D L M N).hom =
      permuteMap (M := sumTensorObj D (sumTensorObj D L M) N)
        (N := sumTensorObj D L (sumTensorObj D M N)) (Equiv.prodAssoc _ _ _)
        (fun i => eqToHom (congrArg (Object.mk (R := D))
          (List.append_assoc (L.X i.1.1).word (M.X i.1.2).word (N.X i.2).word))) := rfl

private theorem sumAppendContract_assoc_of_words
    (hc : ∀ U V W : ErasedWord S,
      (tensorQ D (appendContract D U V).hom (𝟙 (pos D (rep W))) : pos D _ ⟶ pos D _) ≫
        (appendContract D (U ++ V) W).hom ≫
        (toPositive D).map (eqToHom (congrArg (Object.mk (R := D)) (List.append_assoc U V W))) =
      eqToHom (wordAssocObj D (pos D (rep U)) (pos D (rep V)) (pos D (rep W))) ≫
        (tensorQ D (𝟙 (pos D (rep U))) (appendContract D V W).hom : pos D _ ⟶ pos D _) ≫
        (appendContract D U (V ++ W)).hom)
    (L M N : Mat_ (Object D)) :
    Diagram.sumTensorMap D (sumAppendContract I χ τ L M).hom (𝟙 ((Φ).obj N)) ≫
      (sumAppendContract I χ τ (sumTensorObj D L M) N).hom ≫ (Φ).map (sumAssociator D L M N).hom =
    (Diagram.sumAssociator D ((Φ).obj L) ((Φ).obj M) ((Φ).obj N)).hom ≫
      Diagram.sumTensorMap D (𝟙 ((Φ).obj L)) (sumAppendContract I χ τ M N).hom ≫
      (sumAppendContract I χ τ L (sumTensorObj D M N)).hom := by
  simp only [contractionPerm, erasedAssocPerm, positiveAssocPerm, mapPerm,
    permId ((Φ).obj L), permId ((Φ).obj N), permTensor, permComp]
  apply congrArg (permuteMap (M := Diagram.sumTensorObj D (Diagram.sumTensorObj D ((Φ).obj L) ((Φ).obj M)) ((Φ).obj N))
    (N := (Φ).obj (sumTensorObj D L (sumTensorObj D M N))) (Equiv.prodAssoc _ _ _))
  funext q
  exact hc (L.X q.1.1).word (M.X q.1.2).word (N.X q.2).word

section Composition
variable {B G : Type*} [Category B] [Category G]
  {P : Semigroupal B} {Q : Semigroupal G} {E : B ⥤ G}

private theorem compose_assoc (s : P.Comparison Q E) {U V W UV VW X Y : B}
    (l : P.tensor U V ⟶ UV) (r : P.tensor V W ⟶ VW)
    (ll : P.tensor UV W ⟶ X) (rr : P.tensor U VW ⟶ Y) (a : X ⟶ Y)
    (hc : P.tensorMap l (𝟙 W) ≫ ll ≫ a =
      (P.assocIso U V W).hom ≫ P.tensorMap (𝟙 U) r ≫ rr) :
    Q.tensorMap ((s.μ U V).hom ≫ E.map l) (𝟙 (E.obj W)) ≫
      ((s.μ UV W).hom ≫ E.map ll) ≫ E.map a =
    (Q.assocIso (E.obj U) (E.obj V) (E.obj W)).hom ≫
      Q.tensorMap (𝟙 (E.obj U)) ((s.μ V W).hom ≫ E.map r) ≫ (s.μ U VW).hom ≫ E.map rr := by
  have lc := Q.tensor_comp (s.μ U V).hom (𝟙 (E.obj W)) (E.map l) (𝟙 _)
  have rc := Q.tensor_comp (𝟙 (E.obj U)) (s.μ V W).hom (𝟙 _) (E.map r)
  simp only [Category.id_comp] at lc rc
  have ln := (s.natural l (𝟙 W)).symm
  have rn := (s.natural (𝟙 U) r).symm
  rw [E.map_id W] at ln
  rw [E.map_id U] at rn
  rw [lc, rc]
  simp only [Category.assoc]
  rw [← Category.assoc (Q.tensorMap (E.map l) (𝟙 _)), ln, Category.assoc,
    ← Category.assoc (Q.tensorMap (𝟙 _) (E.map r)), rn, Category.assoc]
  simp only [← E.map_comp]
  rw [hc]
  simp only [E.map_comp, Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun z => z ≫ E.map (P.tensorMap (𝟙 U) r) ≫ E.map rr) (s.assoc U V W)

end Composition

variable [Fintype S] {τ} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "F" => Equivalence.functor (evaluationEquivalence I χ τ hτ)
local notation "T" => familyTensorMap I
local notation "c" => sumAppendContract I χ τ

include hτ in
/-- The three external indices reindex canonically, and on each index the
boundary contraction is independent of the parenthesization. -/
theorem sumAppendContract_assoc (L M N : Mat_ (Object D)) :
    Diagram.sumTensorMap D (c L M).hom (𝟙 ((Φ).obj N)) ≫ (c (sumTensorObj D L M) N).hom ≫
        (Φ).map (sumAssociator D L M N).hom =
      (Diagram.sumAssociator D ((Φ).obj L) ((Φ).obj M) ((Φ).obj N)).hom ≫
        Diagram.sumTensorMap D (𝟙 ((Φ).obj L)) (c M N).hom ≫ (c L (sumTensorObj D M N)).hom :=
  sumAppendContract_assoc_of_words I χ τ (appendContract_assoc I χ hτ) L M N

/-- Strong associativity of the erased finite-sum evaluation for the literal
list reassociator and the specified channel-family associator. -/
theorem sumComparison_assoc (L M N : Mat_ (Object D)) :
    T (sumComparison I χ hτ L M).hom (𝟙 ((F).obj N)) ≫
      (sumComparison I χ hτ (sumTensorObj D L M) N).hom ≫ (F).map (sumAssociator D L M N).hom =
    (familyAssociator I χ hτ ((F).obj L) ((F).obj M) ((F).obj N)).hom ≫
      T (𝟙 ((F).obj L)) (sumComparison I χ hτ M N).hom ≫
        (sumComparison I χ hτ L (sumTensorObj D M N)).hom :=
  compose_assoc (treeBasisSemigroupalEquivalence I χ hτ).comparison
    (U := (Φ).obj L) (V := (Φ).obj M) (W := (Φ).obj N)
    (c L M).hom (c M N).hom (c (sumTensorObj D L M) N).hom (c L (sumTensorObj D M N)).hom
    ((Φ).map (sumAssociator D L M N).hom) (sumAppendContract_assoc I χ hτ L M N)

end ErasedWord
end TYSemigroups.Diagram
