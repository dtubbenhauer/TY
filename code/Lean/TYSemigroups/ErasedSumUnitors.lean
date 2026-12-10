import TYSemigroups.ErasedSumComparison
import TYSemigroups.ErasedUnitLaws

/-! At the additive envelope, a tensor with the unit introduces a singleton
summand index and concatenates the empty list. The unitors remove precisely
those indices; their images use the prescribed contraction on each summand. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.ErasedWord
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
  (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ
local notation "Φ" => sumToPositive (I := I) (χ := χ) (τ := τ)
local notation "𝕌" => sumUnit (I := I) (χ := χ) (τ := τ)

/-- Remove the singleton index on the left and the empty list at that boundary. -/
noncomputable def sumLeftUnitor (M : Mat_ (Object D)) : sumTensorObj D 𝕌 M ≅ M :=
  permuteIso (Equiv.punitProd M.ι) (fun i => eqToIso (show
    (sumTensorObj D 𝕌 M).X i = M.X i.2 from rfl))

/-- Remove the singleton index on the right and the empty list at that boundary. -/
noncomputable def sumRightUnitor (M : Mat_ (Object D)) : sumTensorObj D M 𝕌 ≅ M :=
  permuteIso (Equiv.prodPUnit M.ι) (fun i => eqToIso (show
    (sumTensorObj D M 𝕌).X i = M.X i.1 from congrArg Object.mk (List.append_nil _)))

variable {τ} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "B" => fixedBlockFunctor I χ τ hτ
local notation "E" => Diagram.additiveEvaluation I χ τ hτ
local notation "F" => Equivalence.functor (evaluationEquivalence I χ τ hτ)
local notation "P" => sumTerms I χ hτ
local notation "T" => familyTensorMap I

/-- A permutation matrix enters the corresponding single target summand. -/
private theorem permutation_ι {M N : DiagramSum D} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    biproduct.ι (P M) i ≫ (E).map (permuteMap e a) =
      (B).map (a i) ≫ biproduct.ι (P N) (e i) := by
  classical
  apply biproduct.hom_ext (f := P N)
  intro j
  rw [Category.assoc, additiveEvaluation_component, Category.assoc]
  by_cases h : e i = j
  · subst j; simp [permuteMap]
  · simp [permuteMap, h]

omit [Fintype S] in
private theorem map_permutation {M N : Mat_ (Object D)} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) :
    (Φ).map (permuteMap e a) = permuteMap (M := (Φ).obj M) (N := (Φ).obj N)
      e (fun i => (toPositive D).map (a i)) := by
  classical
  apply Mat_.hom_ext
  intro i j
  change (toPositive D).map (permuteMap e a i j) = _
  by_cases h : e i = j
  · subst j
    simp [permuteMap]
  · simp [permuteMap, h]

omit [Fintype S] in
private theorem emptyLeft (X : Object D) :
    (appendContract D [] X.word).hom ≫ (toPositive D).map (eqToHom
      (show Object.mk (R := D) ([] ++ X.word) = X from by cases X; rfl)) =
      (leftContract D (rep X.word)).hom := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

omit [Fintype S] in
private theorem emptyRight (X : Object D) :
    (appendContract D X.word []).hom ≫ (toPositive D).map (eqToHom
      (show Object.mk (R := D) (X.word ++ []) = X from congrArg Object.mk (List.append_nil _))) =
      (rightContract D (rep X.word)).hom := by
  rw [eqToHom_map]
  exact appendContract_nil_hom I χ (τ := τ) X.word

private theorem unit_ι :
    (sumUnitIso I χ hτ).hom = (fixedUnitIso I χ hτ).hom ≫
      biproduct.ι (P ((Φ).obj 𝕌)) PUnit.unit := by
  change _ ≫ _ = _
  congr 1
  apply biproduct.hom_ext (f := P ((Φ).obj 𝕌))
  intro j
  cases j
  change biproduct.lift (fun _ : PUnit => 𝟙 _) ≫ biproduct.π _ PUnit.unit = _
  simp
  rfl

private theorem erased_permutation_ι {M N : Mat_ (Object D)} (e : M.ι ≃ N.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    biproduct.ι (P ((Φ).obj M)) i ≫ (F).map (permuteMap e a) =
      (B).map ((toPositive D).map (a i)) ≫ biproduct.ι (P ((Φ).obj N)) (e i) := by
  change _ ≫ (E).map ((Φ).map _) = _
  rw [map_permutation, permutation_ι]
  rfl

private theorem append_ι (M N : Mat_ (Object D)) (i : M.ι) (j : N.ι) :
    biproduct.ι (P (Diagram.sumTensorObj D ((Φ).obj M) ((Φ).obj N))) (i,j) ≫
      (E).map (sumAppendContract I χ τ M N).hom =
    (B).map (appendContract D (M.X i).word (N.X j).word).hom ≫
      biproduct.ι (P ((Φ).obj (sumTensorObj D M N))) (i,j) :=
  permutation_ι I χ hτ (M := Diagram.sumTensorObj D ((Φ).obj M) ((Φ).obj N))
    (N := (Φ).obj (sumTensorObj D M N)) (Equiv.refl _) _ (i,j)

private theorem left_entries (M : Mat_ (Object D)) (i : M.ι) :
    biproduct.ι (P (Diagram.sumTensorObj D ((Φ).obj 𝕌) ((Φ).obj M))) (PUnit.unit,i) ≫
      (E).map (sumAppendContract I χ τ 𝕌 M).hom ≫ (F).map (sumLeftUnitor I χ τ M).hom =
    (B).map (leftContract D (rep (M.X i).word)).hom ≫ biproduct.ι (P ((Φ).obj M)) i := by
  rw [← Category.assoc, append_ι, Category.assoc]
  unfold sumLeftUnitor permuteIso
  rw [erased_permutation_ι, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun f => (B).map f ≫ biproduct.ι (P ((Φ).obj M)) i) (emptyLeft I χ (M.X i))

private theorem right_entries (M : Mat_ (Object D)) (i : M.ι) :
    biproduct.ι (P (Diagram.sumTensorObj D ((Φ).obj M) ((Φ).obj 𝕌))) (i,PUnit.unit) ≫
      (E).map (sumAppendContract I χ τ M 𝕌).hom ≫ (F).map (sumRightUnitor I χ τ M).hom =
    (B).map (rightContract D (rep (M.X i).word)).hom ≫ biproduct.ι (P ((Φ).obj M)) i := by
  rw [← Category.assoc, append_ι, Category.assoc]
  unfold sumRightUnitor permuteIso
  rw [erased_permutation_ι, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun f => (B).map f ≫ biproduct.ι (P ((Φ).obj M)) i) (emptyRight I χ (M.X i))

private theorem left_ext {ι : Type} [Fintype ι] (V : ι → ChannelFamily.{u} (Option S) k)
    {Z : ChannelFamily.{u} (Option S) k} {f g : familyTensor I (familyUnit.{u,0} S k) (⨁ V) ⟶ Z}
    (h : ∀ i, T (𝟙 (familyUnit.{u,0} S k)) (biproduct.ι V i) ≫ f =
      T (𝟙 (familyUnit.{u,0} S k)) (biproduct.ι V i) ≫ g) : f = g := by
  apply (cancel_epi (familyLeftUnitor I (⨁ V)).inv).1
  apply biproduct.hom_ext' (f := V)
  intro i
  have hi := familyLeftUnitor_inv_natural.{u,0} I (biproduct.ι V i)
  calc
    _ = ((familyLeftUnitor I (V i)).inv ≫ T (𝟙 (familyUnit.{u,0} S k)) (biproduct.ι V i)) ≫ f := by rw [hi, Category.assoc]
    _ = ((familyLeftUnitor I (V i)).inv ≫ T (𝟙 (familyUnit.{u,0} S k)) (biproduct.ι V i)) ≫ g := by rw [Category.assoc, h, Category.assoc]
    _ = _ := by rw [hi, Category.assoc]

/-- Evaluation sends the left empty-word contraction on finite sums to the
root-graded left unitor, using the specified unit and tensor comparisons. -/
theorem sumLeftUnitor_image (M : Mat_ (Object D)) :
    T (sumUnitIso I χ hτ).hom (𝟙 ((F).obj M)) ≫
      (sumComparison I χ hτ 𝕌 M).hom ≫ (F).map (sumLeftUnitor I χ τ M).hom =
    (familyLeftUnitor I ((F).obj M)).hom := by
  apply left_ext I (P ((Φ).obj M))
  intro i
  have splitUnit : T (𝟙 (familyUnit.{u,0} S k)) (biproduct.ι (P ((Φ).obj M)) i) ≫
      T (sumUnitIso I χ hτ).hom (𝟙 (⨁ (P ((Φ).obj M)))) =
      T (fixedUnitIso I χ hτ).hom (𝟙 (P ((Φ).obj M) i)) ≫
      T (biproduct.ι (P ((Φ).obj 𝕌)) PUnit.unit) (biproduct.ι (P ((Φ).obj M)) i) := by
    rw [← familyTensorMap_comp, ← familyTensorMap_comp, unit_ι]
    simp
  erw [← Category.assoc, splitUnit, Category.assoc, familyLeftUnitor_natural.{u,0} I (biproduct.ι (P ((Φ).obj M)) i)]
  change _ ≫ _ ≫ ((sumTensorComparison I χ hτ ((Φ).obj 𝕌) ((Φ).obj M)).hom ≫ _) ≫ _ = _
  rw [Category.assoc, sumTensorComparison_ι_assoc]
  erw [left_entries I χ hτ M i]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ biproduct.ι (P ((Φ).obj M)) i)
    (fixedUnitIso_left I χ hτ (((Φ).obj M).X i))

private theorem right_ext {ι : Type} [Fintype ι] (V : ι → ChannelFamily.{u} (Option S) k)
    {Z : ChannelFamily.{u} (Option S) k} {f g : familyTensor I (⨁ V) (familyUnit.{u,0} S k) ⟶ Z}
    (h : ∀ i, T (biproduct.ι V i) (𝟙 (familyUnit.{u,0} S k)) ≫ f =
      T (biproduct.ι V i) (𝟙 (familyUnit.{u,0} S k)) ≫ g) : f = g := by
  apply (cancel_epi (familyRightUnitor I (⨁ V)).inv).1
  apply biproduct.hom_ext' (f := V)
  intro i
  have hi := familyRightUnitor_inv_natural.{u,0} I (biproduct.ι V i)
  calc
    _ = ((familyRightUnitor I (V i)).inv ≫ T (biproduct.ι V i) (𝟙 (familyUnit.{u,0} S k))) ≫ f := by rw [hi, Category.assoc]
    _ = ((familyRightUnitor I (V i)).inv ≫ T (biproduct.ι V i) (𝟙 (familyUnit.{u,0} S k))) ≫ g := by rw [Category.assoc, h, Category.assoc]
    _ = _ := by rw [hi, Category.assoc]

/-- Evaluation sends the right empty-word contraction on finite sums to the
root-graded right unitor, using the specified unit and tensor comparisons. -/
theorem sumRightUnitor_image (M : Mat_ (Object D)) :
    T (𝟙 ((F).obj M)) (sumUnitIso I χ hτ).hom ≫
      (sumComparison I χ hτ M 𝕌).hom ≫ (F).map (sumRightUnitor I χ τ M).hom =
    (familyRightUnitor I ((F).obj M)).hom := by
  apply right_ext I (P ((Φ).obj M))
  intro i
  have splitUnit : T (biproduct.ι (P ((Φ).obj M)) i) (𝟙 (familyUnit.{u,0} S k)) ≫
      T (𝟙 (⨁ (P ((Φ).obj M)))) (sumUnitIso I χ hτ).hom =
      T (𝟙 (P ((Φ).obj M) i)) (fixedUnitIso I χ hτ).hom ≫
      T (biproduct.ι (P ((Φ).obj M)) i) (biproduct.ι (P ((Φ).obj 𝕌)) PUnit.unit) := by
    rw [← familyTensorMap_comp, ← familyTensorMap_comp, unit_ι]
    simp
  erw [← Category.assoc, splitUnit, Category.assoc, familyRightUnitor_natural.{u,0} I (biproduct.ι (P ((Φ).obj M)) i)]
  change _ ≫ _ ≫ ((sumTensorComparison I χ hτ ((Φ).obj M) ((Φ).obj 𝕌)).hom ≫ _) ≫ _ = _
  rw [Category.assoc, sumTensorComparison_ι_assoc]
  erw [right_entries I χ hτ M i]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ biproduct.ι (P ((Φ).obj M)) i)
    (fixedUnitIso_right I χ hτ (((Φ).obj M).X i))

end TYSemigroups.Diagram.ErasedWord
