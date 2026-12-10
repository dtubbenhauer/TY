import TYSemigroups.UnitTriangle
import TYSemigroups.UnitNaturality
import TYSemigroups.TensorNaturality

/-! Unit coherence of the same splitting-coordinate tensorator used on
nonempty words. Reduce to each fixed comb by naturality of the canonical
diagrammatic contractions of the global unit. -/

namespace TYSemigroups.Diagram

universe u
open CategoryTheory ErasedWord
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ
local notation "B" => fixedBlockFunctor I χ τ hτ
local notation "oneW" => (Word.one (some (1 : S)))
attribute [local instance] CombFamily.finiteIndex

/-- The one tree on the global unit strand matches the unit family. -/
def globalStrandCopy (t : Option S) :
    (familyUnit.{u,0} S k).index t ≃ (fixedComb D).Index oneW t where
  toFun a := by obtain ⟨⟨h⟩⟩ := a; subst t; exact .leaf _
  invFun p := by change FusionProjection I (.of (some 1)) t at p; cases p; exact ⟨⟨rfl⟩⟩
  left_inv a := by obtain ⟨⟨h⟩⟩ := a; subst t; rfl
  right_inv p := by change FusionProjection I (.of (some 1)) t at p; cases p; rfl

noncomputable def fixedUnitIso : familyUnit.{u,0} S k ≅ (B).obj ⟨oneW⟩ :=
  reindexFamily (globalStrandCopy I χ (τ := τ))

private theorem fixedUnitIso_col :
    (fixedUnitIso I χ hτ).hom (some 1) (Pi.basisFun k _ ⟨⟨rfl⟩⟩) =
      Pi.basisFun k _ ((fixedComb D).strand (some 1)) := by
  classical
  funext j
  change FusionProjection I (.of (some (1:S))) (some 1) at j
  cases j
  simp [fixedUnitIso, reindexFamily, LinearEquiv.funCongrLeft, Pi.basisFun_apply, Pi.single_apply,
    globalStrandCopy, fixedComb]

private theorem tensor_graft_column (U V : Word S) (t : Option S) (c : TensorChannel I U V t) :
    strandColumn I χ hτ (U.append V) t (compQ D
      (ofRaw D (Raw.incl c.leftRoot c.rightRoot ⟨t,c.allowed⟩))
      (tensorQ D ((fixedComb D).J (U := U) c.leftTree) ((fixedComb D).J (U := V) c.rightTree))) =
    (fixedTensorIso I χ hτ ⟨U⟩ ⟨V⟩).hom t (Pi.basisFun k _ c) := by
  classical
  rw [← realize_tensorComparison I χ hτ U V t c, strandColumn_realize]
  change _ = Finsupp.linearEquivFunOnFinite k k _ (tensorComparison I χ hτ U V t
    ((Finsupp.linearEquivFunOnFinite k k _).symm _))
  rw [Pi.basisFun_apply, Finsupp.linearEquivFunOnFinite_symm_single]
  rfl

private theorem leftContract_col (U : Word S) (t : Option S) (j : (fixedComb D).Index U t) :
    (B).map (leftContract D U).hom t ((fixedTensorIso I χ hτ ⟨oneW⟩ ⟨U⟩).hom t
      (Pi.basisFun k _ ⟨some 1,t,(fixedComb D).strand _,j,(outputs_global_left I t t).mpr rfl⟩)) =
      Pi.basisFun k _ j := by
  let v : outputs I (some 1) t := ⟨t,(outputs_global_left I t t).mpr rfl⟩
  let c : TensorChannel I oneW U t := ⟨some 1,t,(fixedComb D).strand _,j,v.property⟩
  change fixedTreeEvaluation I χ τ hτ _ _ _ t ((fixedTensorIso I χ hτ _ _).hom t (Pi.basisFun k _ c)) = _
  rw [← tensor_graft_column, ← strandColumn_post, ← strandColumn_inclusion I χ hτ U t]
  apply congrArg (strandColumn I χ hτ U t)
  change compQ D (compQ D (ofRaw D (Raw.incl (some 1) t v))
    (tensorQ D ((fixedComb D).J ((fixedComb D).strand (some 1))) ((fixedComb D).J j)))
    (leftContract D U).hom = (fixedComb D).J j
  rw [(fixedComb D).strand_J, compQ_assoc, leftContract_natural I χ hτ,
    ← compQ_assoc]
  change compQ D (compQ D (ofRaw D (Raw.incl _ _ v)) (ofRaw D (Raw.proj _ _ v))) ((fixedComb D).J j) = _
  rw [vertex_cancel, compQ_id_left]

private theorem rightContract_col (U : Word S) (t : Option S) (i : (fixedComb D).Index U t) :
    (B).map (rightContract D U).hom t ((fixedTensorIso I χ hτ ⟨U⟩ ⟨oneW⟩).hom t
      (Pi.basisFun k _ ⟨t,some 1,i,(fixedComb D).strand _,(outputs_global_right I t t).mpr rfl⟩)) =
      Pi.basisFun k _ i := by
  let v : outputs I t (some 1) := ⟨t,(outputs_global_right I t t).mpr rfl⟩
  let c : TensorChannel I U oneW t := ⟨t,some 1,i,(fixedComb D).strand _,v.property⟩
  change fixedTreeEvaluation I χ τ hτ _ _ _ t ((fixedTensorIso I χ hτ _ _).hom t (Pi.basisFun k _ c)) = _
  rw [← tensor_graft_column, ← strandColumn_post, ← strandColumn_inclusion I χ hτ U t]
  apply congrArg (strandColumn I χ hτ U t)
  change compQ D (compQ D (ofRaw D (Raw.incl t (some 1) v))
    (tensorQ D ((fixedComb D).J i) ((fixedComb D).J ((fixedComb D).strand (some 1)))))
    (rightContract D U).hom = (fixedComb D).J i
  rw [(fixedComb D).strand_J, compQ_assoc, rightContract_natural I χ hτ,
    ← compQ_assoc]
  rw [show (rightContract D (Word.one t)).hom = (rightVertex D t).hom by
    simp only [Word.one, rightContract]]
  change compQ D (compQ D (ofRaw D (Raw.incl _ _ v)) (ofRaw D (Raw.proj _ _ v))) ((fixedComb D).J i) = _
  rw [vertex_cancel, compQ_id_left]


/-- Left unit coherence for the block evaluation and the prescribed fusion
projection which removes the global unit strand. -/
theorem fixedUnitIso_left (U : Object D) :
    familyTensorMap I (fixedUnitIso I χ hτ).hom (𝟙 ((B).obj U)) ≫
      (fixedTensorIso I χ hτ ⟨oneW⟩ U).hom ≫ (B).map (leftContract D U.word).hom =
        (familyLeftUnitor I ((B).obj U)).hom := by
  classical
  funext t
  apply (Pi.basisFun k _).ext
  rintro ⟨x,y,⟨⟨hx⟩⟩,j,h⟩
  subst x
  have e := (outputs_global_left I y t).mp h
  subst y
  change (B).map (leftContract D U.word).hom t ((fixedTensorIso I χ hτ _ U).hom t
    (familyTensorMap I (fixedUnitIso I χ hτ).hom (𝟙 ((B).obj U)) t (Pi.basisFun k _ _))) = _
  erw [familyTensorMap_basis_of_map_basis I _ _ h _ j _ j (fixedUnitIso_col I χ hτ) rfl, leftContract_col]
  funext y
  change Pi.basisFun k _ j y = Pi.basisFun k _ _ ((leftUnitCopy I ((B).obj U) t).symm y)
  have hsame (a : ((B).obj U).index t) :
      (leftUnitCopy I ((B).obj U) t).symm a = ⟨some 1,t,⟨⟨rfl⟩⟩,a,h⟩ := rfl
  rw [← hsame j]
  simp only [Pi.basisFun_apply, Pi.single_apply]
  by_cases eq : y = j
  · subst y; exact (if_pos rfl).trans (if_pos rfl).symm
  · exact (if_neg eq).trans (if_neg (fun H => eq ((leftUnitCopy I ((B).obj U) t).symm.injective H))).symm

/-- Right unit coherence for the same evaluation. -/
theorem fixedUnitIso_right (U : Object D) :
    familyTensorMap I (𝟙 ((B).obj U)) (fixedUnitIso I χ hτ).hom ≫
      (fixedTensorIso I χ hτ U ⟨oneW⟩).hom ≫ (B).map (rightContract D U.word).hom =
        (familyRightUnitor I ((B).obj U)).hom := by
  classical
  funext t
  apply (Pi.basisFun k _).ext
  rintro ⟨x,y,i,⟨⟨hy⟩⟩,h⟩
  subst y
  have e := (outputs_global_right I x t).mp h
  subst x
  change (B).map (rightContract D U.word).hom t ((fixedTensorIso I χ hτ U _).hom t
    (familyTensorMap I (𝟙 ((B).obj U)) (fixedUnitIso I χ hτ).hom t (Pi.basisFun k _ _))) = _
  erw [familyTensorMap_basis_of_map_basis I _ _ h i _ i _ rfl (fixedUnitIso_col I χ hτ), rightContract_col]
  funext x
  change Pi.basisFun k _ i x = Pi.basisFun k _ _ ((rightUnitCopy I ((B).obj U) t).symm x)
  have hsame (a : ((B).obj U).index t) :
      (rightUnitCopy I ((B).obj U) t).symm a = ⟨t,some 1,a,⟨⟨rfl⟩⟩,h⟩ := rfl
  rw [← hsame i]
  simp only [Pi.basisFun_apply, Pi.single_apply]
  by_cases eq : x = i
  · subst x; exact (if_pos rfl).trans (if_pos rfl).symm
  · exact (if_neg eq).trans (if_neg (fun H => eq ((rightUnitCopy I ((B).obj U) t).symm.injective H))).symm

end TYSemigroups.Diagram
