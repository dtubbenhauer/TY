import TYSemigroups.DirectSumComparison
import TYSemigroups.WordTensorCoherence
import TYSemigroups.AssociatorNaturality

/-! # Tensor coherence after extension to the additive envelope -/

open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ
local notation "E" => additiveEvaluation I χ τ hτ
local notation "B" => fixedBlockFunctor I χ τ hτ
local notation "T" => familyTensorMap I
local notation "μ" => sumTensorComparison I χ hτ
local notation "μ₀" => fixedTensorIso I χ hτ
local notation "α" => familyAssociator I χ hτ
local notation "F" => sumTerms I χ hτ
local notation "𝕋" => sumTensorObj D

omit [Fintype S] in
private theorem assoc_mat_same (L M N : DiagramSum D) (i : L.ι) (j : M.ι) (l : N.ι) :
    (sumAssociator D L M N).hom ((i,j),l) (i,j,l) = eqToHom (wordAssocObj D (L.X i) (M.X j) (N.X l)) := by
  classical
  have e : (Equiv.prodAssoc L.ι M.ι N.ι) ((i,j),l) = (i,j,l) := rfl
  simp [sumAssociator, permuteIso, permuteMap, e]
  exact fun hn => (hn rfl).elim

omit [Fintype S] in
private theorem assoc_mat_ne (L M N : DiagramSum D) (i : L.ι) (j : M.ι) (l : N.ι)
    (q : L.ι × M.ι × N.ι) (h : (i,j,l) ≠ q) :
    (sumAssociator D L M N).hom ((i,j),l) q = 0 := by
  classical
  have e : (Equiv.prodAssoc L.ι M.ι N.ι) ((i,j),l) ≠ q := h
  simp [sumAssociator, permuteIso, permuteMap, e]
  exact fun he => (h he).elim

/-- On each triple of summands the permutation in the additive associator
is the evaluation of the flat-word reassociation isomorphism. -/
@[reassoc (attr := simp)]
theorem additiveEvaluation_assoc_ι (L M N : DiagramSum D) (i : L.ι) (j : M.ι) (l : N.ι) :
    biproduct.ι (F (𝕋 (𝕋 L M) N)) ((i,j),l) ≫ (E).map (sumAssociator D L M N).hom =
      (B).map (eqToHom (wordAssocObj D (L.X i) (M.X j) (N.X l))) ≫
        biproduct.ι (F (𝕋 L (𝕋 M N))) (i,j,l) := by
  classical
  apply biproduct.hom_ext (f := F (𝕋 L (𝕋 M N)))
  intro q
  rw [Category.assoc, additiveEvaluation_component, Category.assoc]
  by_cases e : (i,j,l) = q
  · subst q
    rw [biproduct.ι_π_self, assoc_mat_same]
    exact (Category.comp_id _).symm
  · rw [biproduct.ι_π_ne _ e, assoc_mat_ne I χ L M N i j l q e, Functor.map_zero]
    exact comp_zero.symm

/-- Moving three product inclusions past the first comparison. -/
private theorem left_inclusions (L M N : DiagramSum D) (i : L.ι) (j : M.ι) (l : N.ι) :
    T (T (biproduct.ι (F L) i) (biproduct.ι (F M) j)) (biproduct.ι (F N) l) ≫
      T (μ L M).hom (𝟙 ((E).obj N)) =
      T (μ₀ (L.X i) (M.X j)).hom (𝟙 ((B).obj (N.X l))) ≫
        T (biproduct.ι (F (𝕋 L M)) (i,j)) (biproduct.ι (F N) l) := by
  rw [← familyTensorMap_comp, ← familyTensorMap_comp, sumTensorComparison_ι]
  rfl

private theorem right_inclusions (L M N : DiagramSum D) (i : L.ι) (j : M.ι) (l : N.ι) :
    T (biproduct.ι (F L) i) (T (biproduct.ι (F M) j) (biproduct.ι (F N) l)) ≫
      T (𝟙 ((E).obj L)) (μ M N).hom =
      T (𝟙 ((B).obj (L.X i))) (μ₀ (M.X j) (N.X l)).hom ≫
        T (biproduct.ι (F L) i) (biproduct.ι (F (𝕋 M N)) (j,l)) := by
  rw [← familyTensorMap_comp, ← familyTensorMap_comp, sumTensorComparison_ι]
  rfl

/-- Associativity coherence of the tensor comparison on arbitrary finite sums.
The associator on the target is the specified TY recoupling on simple channels. -/
theorem sumTensorComparison_assoc (L M N : DiagramSum D) :
    T (μ L M).hom (𝟙 ((E).obj N)) ≫ (μ (𝕋 L M) N).hom ≫ (E).map (sumAssociator D L M N).hom =
      (α ((E).obj L) ((E).obj M) ((E).obj N)).hom ≫ T (𝟙 ((E).obj L)) (μ M N).hom ≫
        (μ L (𝕋 M N)).hom := by
  apply tripleBiproduct_ext I (F L) (F M) (F N)
  intro i j l
  rw [← Category.assoc, left_inclusions, Category.assoc, sumTensorComparison_ι_assoc]
  rw [additiveEvaluation_assoc_ι]
  have hn : T (T (biproduct.ι (F L) i) (biproduct.ι (F M) j)) (biproduct.ι (F N) l) ≫
    (α ((E).obj L) ((E).obj M) ((E).obj N)).hom =
    (α ((B).obj (L.X i)) ((B).obj (M.X j)) ((B).obj (N.X l))).hom ≫
      T (biproduct.ι (F L) i) (T (biproduct.ι (F M) j) (biproduct.ι (F N) l)) :=
    familyAssociator_natural I χ hτ (biproduct.ι (F L) i) (biproduct.ι (F M) j) (biproduct.ι (F N) l)
  conv_rhs =>
    rw [← Category.assoc, hn, Category.assoc,
      ← Category.assoc (T _ (T _ _)), right_inclusions, Category.assoc, sumTensorComparison_ι]
  simpa only [Category.assoc] using congrArg
    (fun z => z ≫ biproduct.ι (F (𝕋 L (𝕋 M N))) (i,j,l))
    (fixedTensorIso_assoc I χ hτ (L.X i) (M.X j) (N.X l))

end TYSemigroups.Diagram
