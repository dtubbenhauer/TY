import TYSemigroups.FixedBlockComposition
import TYSemigroups.TensorComparison

/-! Coordinates on the diagram space from one strand. Reconstruct a column
by taking the corresponding linear combination of fixed splitting combs. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "E" => fixedTreeEvaluation I χ τ hτ
local notation "C" => fixedComb D
attribute [local instance] CombFamily.finiteIndex

/-- Evaluate an inclusion from a single simple on its unique incoming copy. -/
noncomputable def strandColumn (U : Word S) (r : Option S) :
    Hom D (.one r) U →ₗ[k] ((fixedComb D).Index U r → k) where
  toFun f := E (.one r) U f r (Pi.basisFun k _ ((fixedComb D).strand r))
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

theorem strandColumn_injective (U : Word S) (r : Option S) :
    Function.Injective (strandColumn I χ hτ U r) := by
  intro f g h
  apply (fixedTreeEvaluation_bijective I χ τ hτ (.one r) U).injective
  funext b
  apply (Pi.basisFun k ((fixedComb D).Index (.one r) b)).ext
  intro p
  change FusionProjection I (.of r) b at p
  cases p
  exact h

theorem strandColumn_inclusion (U : Word S) (r : Option S) (i : (fixedComb D).Index U r) :
    strandColumn I χ hτ U r ((fixedComb D).J i) = Pi.basisFun k _ i := by
  classical
  have pair : fixedPairMap I χ τ (.one r) U ⟨r,(fixedComb D).strand r,i⟩ = (fixedComb D).J i := by
    simp [fixedPairMap, (fixedComb D).strand_P]
  rw [← pair]
  funext j
  change E (.one r) U (fixedPairMap I χ τ (.one r) U ⟨r,(fixedComb D).strand r,i⟩) r
    (Pi.basisFun k _ ((fixedComb D).strand r)) j = _
  have entry := congrFun ((TreeBasis.blockCoordinates k ((fixedComb D).Index (.one r)) ((fixedComb D).Index U)).apply_symm_apply
    (fixedCoefficients I χ τ hτ (.one r) U (fixedPairMap I χ τ (.one r) U ⟨r,(fixedComb D).strand r,i⟩))) ⟨r,(fixedComb D).strand r,j⟩
  refine entry.trans ?_
  rw [fixedPairImages I χ τ hτ]
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem strandColumn_post {U V : Word S} {r : Option S}
    (u : Hom D (.one r) U) (f : Hom D U V) :
    strandColumn I χ hτ V r (compQ D u f) = E U V f r (strandColumn I χ hτ U r u) := by
  exact DFunLike.congr_fun (fixedTreeEvaluation_comp I χ τ hτ u f r) _

/-- Reconstruct an inclusion diagram from its fixed-comb splitting coordinates. -/
noncomputable def realizeBlock (U : Word S) (r : Option S) :
    ((fixedComb D).Index U r →₀ k) →ₗ[k] Hom D (.one r) U :=
  (castQ rfl U.leftComb_word).toLinearMap.comp <|
    (Submodule.subtype _).comp (FusionProjection.inclusionBasis I χ hτ U.leftComb r).repr.symm.toLinearMap

theorem realizeBlock_single (U : Word S) (r : Option S) (i : (fixedComb D).Index U r) :
    realizeBlock I χ hτ U r (Finsupp.single i 1) = (fixedComb D).J i := by
  change castQ rfl U.leftComb_word
    (((FusionProjection.inclusionBasis I χ hτ U.leftComb r).repr.symm (Finsupp.single i 1)) :
      Hom D (.one r) (fusionWord U.leftComb)) = _
  rw [← Basis.repr_self (FusionProjection.inclusionBasis I χ hτ U.leftComb r) i,
    LinearEquiv.symm_apply_apply]
  exact congrArg (castQ rfl U.leftComb_word) (Basis.span_apply _ _)

theorem strandColumn_realize (U : Word S) (r : Option S) (v : (fixedComb D).Index U r →₀ k) :
    strandColumn I χ hτ U r (realizeBlock I χ hτ U r v) = (v : (fixedComb D).Index U r → k) := by
  classical
  let F := (strandColumn I χ hτ U r).comp (realizeBlock I χ hτ U r)
  have eq : F = (Finsupp.linearEquivFunOnFinite k k ((fixedComb D).Index U r)).toLinearMap := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change strandColumn I χ hτ U r (realizeBlock I χ hτ U r (Finsupp.single i 1)) = _
    rw [realizeBlock_single, strandColumn_inclusion]
    ext j
    by_cases e : i = j <;> simp [Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply, e, eq_comm]
  exact DFunLike.congr_fun eq v

theorem realizeBlock_injective (U : Word S) (r : Option S) :
    Function.Injective (realizeBlock I χ hτ U r) := by
  intro v w h
  have h' := congrArg (strandColumn I χ hτ U r) h
  exact DFunLike.coe_injective (by simpa only [strandColumn_realize] using h')

/-- On finitely supported coordinates the evaluation uses the existing block
map, conjugated by the finite-index identification with ordinary functions. -/
noncomputable def blockOnFinsupp {U V : Word S} (f : Hom D U V) (r : Option S) :
    ((fixedComb D).Index U r →₀ k) →ₗ[k] ((fixedComb D).Index V r →₀ k) :=
  (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap.comp <|
    (E U V f r).comp (Finsupp.linearEquivFunOnFinite k k _).toLinearMap

theorem realizeBlock_action {U V : Word S} (f : Hom D U V) (r : Option S) (v : (fixedComb D).Index U r →₀ k) :
    realizeBlock I χ hτ V r (blockOnFinsupp I χ hτ f r v) =
      compQ D (realizeBlock I χ hτ U r v) f := by
  apply strandColumn_injective I χ hτ V r
  rw [strandColumn_realize, strandColumn_post, strandColumn_realize]
  exact (Finsupp.linearEquivFunOnFinite k k _).apply_symm_apply _

end TYSemigroups.Diagram
