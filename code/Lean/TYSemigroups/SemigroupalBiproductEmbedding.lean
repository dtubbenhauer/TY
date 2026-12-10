import TYSemigroups.BlackGradedComparison
import TYSemigroups.SemigroupalInverse
import TYSemigroups.EmbeddedLocalCoherence

/-! # Collapsing formal finite sums in a semigroupal category with biproducts -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Semigroupal
open MatTensor
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] (P : Semigroupal C)
local notation "ι" => Mat_.embedding C

def singletonTensor (A B : C) :
    obj P ((ι).obj A) ((ι).obj B) ≅ (ι).obj (P.tensor A B) where
  hom _ _ := 𝟙 _
  inv _ _ := 𝟙 _
  hom_inv_id := by apply Mat_.hom_ext; rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩; simp [Mat_.comp_apply]
  inv_hom_id := by apply Mat_.hom_ext; rintro ⟨⟩ ⟨⟩; simp [Mat_.comp_apply, MatTensor.obj, Fintype.sum_prod_type, Mat_.embedding]

def embeddingComparison (add : P.Biadditive) :
    P.Comparison (P.onSums add) ι where
  «μ» := singletonTensor P
  natural f g := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    simp [singletonTensor, onSums, MatTensor.map, Mat_.comp_apply, MatTensor.obj, Fintype.sum_prod_type, Mat_.embedding]
  assoc U V W := by
    apply Mat_.hom_ext
    rintro ⟨⟨⟨⟩,⟨⟩⟩,⟨⟩⟩ ⟨⟩
    simp [singletonTensor, onSums, MatTensor.associator, Diagram.permuteIso, Diagram.permuteMap,
      MatTensor.map, MatTensor.obj, Fintype.sum_prod_type, Mat_.embedding, Mat_.comp_apply, P.tensor_id]

def singletonBiproduct [HasFiniteBiproducts C] (M : Mat_ C) : M ≅ (ι).obj (⨁ M.X) where
  hom i _ := biproduct.ι M.X i
  inv _ i := biproduct.π M.X i
  hom_inv_id := by
    classical
    apply Mat_.hom_ext; intro i j
    simp [Mat_.comp_apply, Mat_.id_apply, Mat_.embedding, biproduct.ι_π]
  inv_hom_id := by
    apply Mat_.hom_ext; rintro ⟨⟩ ⟨⟩
    simp [Mat_.comp_apply, biproduct.total]

def embeddingEquivalence [HasFiniteBiproducts C] (add : P.Biadditive) :
    P.Equivalence (P.onSums add) := by
  letI : (ι).EssSurj := ⟨fun M => ⟨⨁ M.X, ⟨(singletonBiproduct M).symm⟩⟩⟩
  letI : (ι).IsEquivalence := {}
  exact ⟨(ι).asEquivalence, embeddingComparison P add⟩
end
end TYSemigroups.Semigroupal
