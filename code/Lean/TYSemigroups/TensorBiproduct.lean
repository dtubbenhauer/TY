import TYSemigroups.AdditiveEvaluation
import TYSemigroups.ChannelTensor

/-! # Distributing the tensor comparison over formal finite sums -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
namespace TYSemigroups.Diagram

universe u v w
variable {A : Type v} {S : Type u} {k : Type w} [CommGroup A] [Semigroup S]
    [Fintype A] [Fintype S] [Field k] (I : GroupIdeal A S)

section Distribute
variable {X Y X' Y' : ChannelFamily.{u} (Option S) k}
local notation "T" => familyTensorMap I

theorem familyTensorMap_sum_left {J : Type*} [Fintype J] (f : J → (X ⟶ X')) (g : Y ⟶ Y') :
    T (∑ j, f j) g = ∑ j, T (f j) g := by
  classical
  funext r
  apply (Pi.basisFun k _).ext
  intro c
  let ck := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X.index Y.index r)
  have bas : ck.symm (Pi.basisFun k _ c) = Finsupp.single c 1 := by
    apply ck.injective
    ext q
    simp [ck, Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply]
  change _ = (∑ j, (fun t => familyTensorMap I (f j) g t)) r (Pi.basisFun k _ c)
  simp only [Finset.sum_apply, LinearMap.sum_apply]
  change _ = ∑ j, Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I (f j) g r (ck.symm (Pi.basisFun k _ c)))
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I (∑ j, f j) g r (ck.symm (Pi.basisFun k _ c))) = _
  simp only [bas, tensorCopiesMap, Finsupp.linearCombination_single, one_smul]
  change Finsupp.linearEquivFunOnFinite k k _ (fusionVector I _ (((∑ j, (fun r => f j r)) c.leftRoot)
    (Pi.basisFun k _ c.leftTree)) (g _ (Pi.basisFun k _ c.rightTree))) = _
  simp only [Finset.sum_apply, LinearMap.sum_apply, map_sum]

theorem familyTensorMap_sum_right {J : Type*} [Fintype J] (f : X ⟶ X') (g : J → (Y ⟶ Y')) :
    T f (∑ j, g j) = ∑ j, T f (g j) := by
  classical
  funext r
  apply (Pi.basisFun k _).ext
  intro c
  let ck := Finsupp.linearEquivFunOnFinite k k (FusionCopies I X.index Y.index r)
  have bas : ck.symm (Pi.basisFun k _ c) = Finsupp.single c 1 := by
    apply ck.injective
    ext q
    simp [ck, Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply]
  change _ = (∑ j, (fun t => familyTensorMap I f (g j) t)) r (Pi.basisFun k _ c)
  simp only [Finset.sum_apply, LinearMap.sum_apply]
  change _ = ∑ j, Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I f (g j) r (ck.symm (Pi.basisFun k _ c)))
  change Finsupp.linearEquivFunOnFinite k k _ (tensorCopiesMap I f (∑ j, g j) r (ck.symm (Pi.basisFun k _ c))) = _
  simp only [bas, tensorCopiesMap, Finsupp.linearCombination_single, one_smul]
  change Finsupp.linearEquivFunOnFinite k k _ (fusionVector I _ (f _ (Pi.basisFun k _ c.leftTree)) (((∑ j, (fun r => g j r)) c.rightRoot)
    (Pi.basisFun k _ c.rightTree))) = _
  simp only [Finset.sum_apply, LinearMap.sum_apply, map_sum]

@[simp] theorem familyTensorMap_zero_left (g : Y ⟶ Y') : T (0 : X ⟶ X') g = 0 := by
  simpa using (familyTensorMap_sum_left I (fun _ : Fin 0 => (0 : X ⟶ X')) g)
@[simp] theorem familyTensorMap_zero_right (f : X ⟶ X') : T f (0 : Y ⟶ Y') = 0 := by
  simpa using (familyTensorMap_sum_right I f (fun _ : Fin 0 => (0 : Y ⟶ Y')))

variable {J K : Type} [Fintype J] [Fintype K]
variable (P : J → ChannelFamily.{u} (Option S) k) (Q : K → ChannelFamily.{u} (Option S) k)

/-- The tensor of two biproducts carries a bicone indexed by pairs of summands. -/
noncomputable def tensorBicone : Bicone (fun i : J × K => familyTensor I (P i.1) (Q i.2)) := by
  classical
  refine { pt := familyTensor I (⨁ P) (⨁ Q)
           π := fun i => T (biproduct.π P i.1) (biproduct.π Q i.2)
           ι := fun i => T (biproduct.ι P i.1) (biproduct.ι Q i.2)
           ι_π := ?_ }
  rintro ⟨a,b⟩ ⟨c,d⟩
  rw [← familyTensorMap_comp]
  by_cases ha : a = c
  · subst c
    rw [biproduct.ι_π_self]
    by_cases hb : b = d
    · subst d; rw [biproduct.ι_π_self, familyTensorMap_id]; simp
    · rw [biproduct.ι_π_ne _ hb, familyTensorMap_zero_right]; simp [hb]
  · rw [biproduct.ι_π_ne _ ha, familyTensorMap_zero_left]; simp [ha]

/-- Tensor inclusions resolve the tensor of the two sums. -/
noncomputable def tensorBiconeBilimit : (tensorBicone I P Q).IsBilimit := by
  apply isBilimitOfTotal
  change (∑ i : J × K, T (biproduct.π P i.1) (biproduct.π Q i.2) ≫
    T (biproduct.ι P i.1) (biproduct.ι Q i.2)) = _
  simp_rw [← familyTensorMap_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [← familyTensorMap_sum_right, biproduct.total, ← familyTensorMap_sum_left, biproduct.total,
    familyTensorMap_id]
  rfl

/-- Canonical distribution isomorphism determined by all product inclusions. -/
noncomputable def distributeFamily : familyTensor I (⨁ P) (⨁ Q) ≅
    ⨁ (fun i : J × K => familyTensor I (P i.1) (Q i.2)) :=
  biproduct.uniqueUpToIso _ (tensorBiconeBilimit I P Q)

@[reassoc (attr := simp)]
theorem distributeFamily_ι (i : J × K) :
    T (biproduct.ι P i.1) (biproduct.ι Q i.2) ≫ (distributeFamily I P Q).hom =
    biproduct.ι (fun p : J × K => familyTensor I (P p.1) (Q p.2)) i := by
  classical
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc]
  change _ ≫ (biproduct.lift (tensorBicone I P Q).π) ≫ _ = _
  rw [biproduct.lift_π]
  change (tensorBicone I P Q).ι i ≫ (tensorBicone I P Q).π j = _
  by_cases h : i = j
  · subst j
    rw [bicone_ι_π_self, biproduct.ι_π_self]
  · rw [bicone_ι_π_ne _ h, biproduct.ι_π_ne _ h]

@[reassoc (attr := simp)]
theorem distributeFamily_π (i : J × K) :
    (distributeFamily I P Q).hom ≫ biproduct.π _ i =
      T (biproduct.π P i.1) (biproduct.π Q i.2) := biproduct.lift_π _ i

/-- Product inclusions are jointly epimorphic. -/
theorem tensorBiproduct_ext {Z : ChannelFamily.{u} (Option S) k}
    {f g : familyTensor I (⨁ P) (⨁ Q) ⟶ Z}
    (h : ∀ i j, T (biproduct.ι P i) (biproduct.ι Q j) ≫ f =
      T (biproduct.ι P i) (biproduct.ι Q j) ≫ g) : f = g := by
  have total : (∑ q, (tensorBicone I P Q).π q ≫ (tensorBicone I P Q).ι q) = 𝟙 (familyTensor I (⨁ P) (⨁ Q)) :=
    IsBilimit.total (tensorBiconeBilimit I P Q)
  rw [← Category.id_comp f, ← Category.id_comp g, ← total, sum_comp, sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [Category.assoc]
  exact congrArg (fun z => (tensorBicone I P Q).π (i,j) ≫ z) (h i j)

/-- Triple tensor inclusions are jointly epic for the left bracketing. -/
theorem tripleBiproduct_ext {H : Type} [Fintype H]
    (W : H → ChannelFamily.{u} (Option S) k) {Z : ChannelFamily.{u} (Option S) k}
    {f g : familyTensor I (familyTensor I (⨁ P) (⨁ Q)) (⨁ W) ⟶ Z}
    (h : ∀ i j l, T (T (biproduct.ι P i) (biproduct.ι Q j)) (biproduct.ι W l) ≫ f =
      T (T (biproduct.ι P i) (biproduct.ι Q j)) (biproduct.ι W l) ≫ g) : f = g := by
  let b := tensorBicone I P Q
  let d (ij : J × K) (l : H) :=
    T (b.π ij ≫ b.ι ij) (biproduct.π W l ≫ biproduct.ι W l)
  have tot : ∑ i : (J × K) × H, d i.1 i.2 = 𝟙 _ := by
    change ∑ i : (J × K) × H, T (b.π i.1 ≫ b.ι i.1)
      (biproduct.π W i.2 ≫ biproduct.ι W i.2) = 𝟙 _
    rw [Fintype.sum_prod_type]
    simp_rw [← familyTensorMap_sum_right, biproduct.total, ← familyTensorMap_sum_left]
    have total : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt := IsBilimit.total (tensorBiconeBilimit I P Q)
    rw [total, familyTensorMap_id]
  change f = g
  have ht : ∑ i : (J × K) × H, d i.1 i.2 = 𝟙 (familyTensor I (familyTensor I (⨁ P) (⨁ Q)) (⨁ W)) := tot
  rw [← Category.id_comp f, ← Category.id_comp g, ← ht, sum_comp, sum_comp]
  apply Finset.sum_congr rfl
  rintro ⟨⟨i,j⟩,l⟩ _
  simp only [d, familyTensorMap_comp, Category.assoc]
  exact congrArg (fun z => T (b.π (i,j)) (biproduct.π W l) ≫ z) (h i j l)

variable (W : J × K → ChannelFamily.{u} (Option S) k)
variable (m : ∀ ij, familyTensor I (P ij.1) (Q ij.2) ≅ W ij)

/-- Distribute and then change coordinates separately in each product summand. -/
noncomputable def distributeIsoMap : familyTensor I (⨁ P) (⨁ Q) ≅ ⨁ W :=
  distributeFamily I P Q ≪≫ biproduct.mapIso m

theorem distributeIsoMap_ι (i : J × K) :
    T (biproduct.ι P i.1) (biproduct.ι Q i.2) ≫ (distributeIsoMap I P Q W m).hom =
      (m i).hom ≫ biproduct.ι W i := by
  rw [distributeIsoMap, Iso.trans_hom, biproduct.mapIso_hom, ← Category.assoc,
    distributeFamily_ι I P Q i, biproduct.ι_map]

theorem distributeIsoMap_π (i : J × K) :
    (distributeIsoMap I P Q W m).hom ≫ biproduct.π W i =
      T (biproduct.π P i.1) (biproduct.π Q i.2) ≫ (m i).hom := by
  rw [distributeIsoMap, Iso.trans_hom, biproduct.mapIso_hom, Category.assoc,
    biproduct.map_π, ← Category.assoc, distributeFamily_π I P Q i]

end Distribute

end TYSemigroups.Diagram
