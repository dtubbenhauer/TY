import TYSemigroups.RealizeBlock
import TYSemigroups.ChannelTensor

/-! Naturality of the comparison from fused child-channel spaces to the
fixed-comb space of the concatenated word. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "E" => fixedTreeEvaluation I χ τ hτ
local notation "μ" => tensorComparison I χ hτ
attribute [local instance] CombFamily.finiteIndex

/-- The splitting column of an arbitrary diagram in the fixed target comb. -/
theorem fixedComb_column {U V : Word S} (f : Hom D U V) (r : Option S)
    (i : (fixedComb D).Index U r) :
    compQ D ((fixedComb D).J i) f = ∑ j : (fixedComb D).Index V r,
      E U V f r (Pi.basisFun k _ i) j • (fixedComb D).J j := by
  apply strandColumn_injective I χ hτ V r
  rw [strandColumn_post, strandColumn_inclusion, map_sum]
  simp_rw [map_smul, strandColumn_inclusion]
  simpa only [Pi.basisFun_repr] using
    ((Pi.basisFun k ((fixedComb D).Index V r)).sum_repr (E U V f r (Pi.basisFun k _ i))).symm

omit [Fintype S] in
private theorem cast_grafted {W₁ W₂ W U V X Y Z : Word S}
    (h₁ : W₁ = U) (h₂ : W₂ = V) (h : W₁.append W₂ = W) (h' : W = U.append V)
    (a : Hom D Z (X.append Y)) (b : Hom D X W₁) (c : Hom D Y W₂) :
    castQ rfl h' (castQ rfl h (compQ D a (tensorQ D b c))) =
      compQ D a (tensorQ D (castQ rfl h₁ b) (castQ rfl h₂ c)) := by
  subst U; subst V; subst W
  rfl

/-- An incoming tensor basis vector reconstructs the specified binary
splitting vertex followed by its two fixed child inclusions. -/
theorem realize_tensorComparison (U V : Word S) (t : Option S) (c : TensorChannel I U V t) :
    realizeBlock I χ hτ (U.append V) t (μ U V t (Finsupp.single c 1)) =
      compQ D (ofRaw D (Raw.incl c.leftRoot c.rightRoot ⟨t,c.allowed⟩))
        (tensorQ D ((fixedComb D).J (U := U) c.leftTree) ((fixedComb D).J (U := V) c.rightTree)) := by
  change castQ rfl (U.append V).leftComb_word
    (((FusionProjection.inclusionBasis I χ hτ (U.append V).leftComb t).repr.symm
      (μ U V t (Finsupp.single c 1))) : Hom D (.one t) (fusionWord (U.append V).leftComb)) = _
  rw [tensorComparison_generator]
  exact cast_grafted I χ U.leftComb_word V.leftComb_word (graftBoundary U V) (U.append V).leftComb_word _ _ _

/-- Tensor naturality on arbitrary presented morphisms, in splitting coordinates. -/
theorem tensorComparison_natural {U V U' V' : Word S}
    (f : Hom D U U') (g : Hom D V V') (t : Option S) :
    (blockOnFinsupp I χ hτ (tensorQ D f g) t).comp (μ U V t).toLinearMap =
      (μ U' V' t).toLinearMap.comp (tensorCopiesMap I (E U U' f) (E V V' g) t) := by
  classical
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  change blockOnFinsupp I χ hτ (tensorQ D f g) t (μ U V t (Finsupp.single c 1)) =
    μ U' V' t (tensorCopiesMap I (E U U' f) (E V V' g) t (Finsupp.single c 1))
  apply realizeBlock_injective I χ hτ (U'.append V') t
  rw [realizeBlock_action, realize_tensorComparison, compQ_assoc, ← tensorQ_interchange,
    fixedComb_column I χ hτ f, fixedComb_column I χ hτ g, tensorCopiesMap_single]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  exact congrArg (_ • ·) (realize_tensorComparison I χ hτ U' V' t
    ⟨c.leftRoot,c.rightRoot,i,j,c.allowed⟩).symm

open CategoryTheory

local notation "B" => fixedBlockFunctor I χ τ hτ

/-- The tensorator in the ordinary coordinate spaces of the fixed-block functor. -/
noncomputable def fixedTensorIso (U V : Object D) :
    familyTensor I ((B).obj U) ((B).obj V) ≅ (B).obj ⟨U.word.append V.word⟩ := by
  let m (t : Option S) : ((familyTensor I ((B).obj U) ((B).obj V)).index t → k) ≃ₗ[k]
      ((fixedComb D).Index (U.word.append V.word) t → k) :=
    (Finsupp.linearEquivFunOnFinite k k _).symm.trans <|
      (μ U.word V.word t).trans (Finsupp.linearEquivFunOnFinite k k _)
  exact
    { hom := fun t => (m t).toLinearMap
      inv := fun t => (m t).symm.toLinearMap
      hom_inv_id := by funext t; apply LinearMap.ext; intro x; exact (m t).symm_apply_apply x
      inv_hom_id := by funext t; apply LinearMap.ext; intro x; exact (m t).apply_symm_apply x }

/-- Naturality of the actual target tensor isomorphism, as an equality
of degree-preserving morphisms in the category of ambient channel families. -/
theorem fixedTensorIso_natural {U V U' V' : Object D} (f : U ⟶ U') (g : V ⟶ V') :
    (fixedTensorIso I χ hτ U V).hom ≫
        (B).map (X := ⟨U.word.append V.word⟩) (Y := ⟨U'.word.append V'.word⟩) (tensorQ D f g) =
      familyTensorMap I ((B).map f) ((B).map g) ≫ (fixedTensorIso I χ hτ U' V').hom := by
  funext t
  apply LinearMap.ext
  intro x
  let input := (Finsupp.linearEquivFunOnFinite k k _).symm x
  let tensorOutput := tensorCopiesMap I (E _ _ f) (E _ _ g) t input
  let read := Finsupp.linearEquivFunOnFinite k k ((fixedComb D).Index (U'.word.append V'.word) t)
  have h := DFunLike.congr_fun (tensorComparison_natural I χ hτ f g t) input
  change blockOnFinsupp I χ hτ (tensorQ D f g) t (μ _ _ t input) = μ _ _ t tensorOutput at h
  change E _ _ (tensorQ D f g) t ((Finsupp.linearEquivFunOnFinite k k _) (μ _ _ t input)) =
    read (μ _ _ t ((Finsupp.linearEquivFunOnFinite k k _).symm
      ((Finsupp.linearEquivFunOnFinite k k _) tensorOutput)))
  rw [LinearEquiv.symm_apply_apply, ← h]
  exact (read.apply_symm_apply _).symm

end TYSemigroups.Diagram
