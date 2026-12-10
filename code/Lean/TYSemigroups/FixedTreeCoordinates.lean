import TYSemigroups.FixedComb
import TYSemigroups.TreePairIndependence
import TYSemigroups.TreeBasis

/-!
# Coordinates on the presented Hom-spaces

Sandwich a diagram between two fixed combs with the same ambient root and
read the resulting simple endomorphism on the path with unit spectator.
This gives the scalar entry of a degree-preserving map of the split words.
Its values on the actual tree pairs are elementary matrices.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- Read the unit-spectator entry of the regular evaluation on the root `r`. -/
noncomputable def rootScalar (r : Option S) : Hom D (.one r) (.one r) →ₗ[k] k where
  toFun f := regularEvaluation I χ τ hτ (.one r) (.one r) f (localLabel I r)
    (some 1) (unitSpectatorEdge _) (unitSpectatorEdge _)
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

@[simp] theorem rootScalar_identity (r : Option S) :
    rootScalar I χ τ hτ r (ofRaw D (Raw.id (.one r))) = 1 := by
  classical
  change (pathInterpretation I χ τ).descend (path_respects I χ τ hτ) _ _
    (ofRaw D (Raw.id (.one r))) _ _ _ _ = 1
  rw [Interpretation.descend_ofRaw]
  change PathTensor.identity k _ _ _ _ _ = 1
  simp [PathTensor.identity, Matrix.one_apply]

variable [Fintype S]


/-- Indices of the elementary maps between fixed combs. -/
abbrev FixedPairs (U V : Word S) := TreeBasis.Pair ((fixedComb D).Index U) ((fixedComb D).Index V)

attribute [local instance] CombFamily.finiteIndex

/-- A generating diagram in the elementary family for the fixed combs. -/
noncomputable def fixedPairMap (U V : Word S) (p : FixedPairs I χ τ U V) : Hom D U V :=
  compQ D ((fixedComb D).P p.2.1) ((fixedComb D).J p.2.2)

/-- The coefficient function before reassembling linear maps on degree blocks. -/
noncomputable def fixedCoefficients (U V : Word S) : Hom D U V →ₗ[k] (FixedPairs I χ τ U V → k) where
  toFun f p := rootScalar I χ τ hτ p.1 (compQ D (compQ D ((fixedComb D).J p.2.1) f) ((fixedComb D).P p.2.2))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Coefficient extraction sends the fixed diagram pairs to the corresponding
distinct elementary matrices, retaining their ambient simple root. -/
theorem fixedPairImages (U V : Word S) :
    TreeBasis.MatrixUnitImages (fixedCoefficients I χ τ hτ U V) (fixedPairMap I χ τ U V) := by
  classical
  apply TreeBasis.matrixUnitImages_iff.mpr
  rintro ⟨a,p,q⟩ ⟨b,p',q'⟩
  change rootScalar I χ τ hτ b
    (compQ D (compQ D ((fixedComb D).J p') (compQ D ((fixedComb D).P p) ((fixedComb D).J q))) ((fixedComb D).P q')) = _
  rw [← compQ_assoc D ((fixedComb D).J p'), compQ_assoc]
  by_cases hr : b = a
  · subst b
    by_cases hp : p' = p
    · subst p'
      rw [(fixedComb D).cancel, compQ_id_left]
      by_cases hq : q' = q
      · subst q'
        simp [(fixedComb D).cancel]
      · rw [(fixedComb D).off q q' (Ne.symm hq), map_zero]
        simp [hq]
    · rw [(fixedComb D).off p' p hp]
      simp [hp]
  · rw [(fixedComb D).other p' p hr]
    have hne : (⟨b,p',q'⟩ : FixedPairs I χ τ U V) ≠ ⟨a,p,q⟩ :=
      fun h => hr (congrArg Sigma.fst h)
    simp [hne]

/-- Identify the spanning set from diagram induction with the range of the
indexed matrix-unit family. -/
theorem fixedSpan_eq_pairSpan (U V : Word S) :
    Submodule.span k (Set.range (fixedPairMap I χ τ U V)) = (fixedComb D).pairSpan U V := by
  congr 1
  ext f
  constructor
  · rintro ⟨⟨r,p,q⟩, rfl⟩
    exact ⟨r,p,q,rfl⟩
  · rintro ⟨r,p,q,rfl⟩
    exact ⟨⟨r,p,q⟩,rfl⟩

/-- Evaluation as a degree-preserving linear map on the two split words. -/
noncomputable def fixedTreeEvaluation (U V : Word S) :
    Hom D U V →ₗ[k] TreeBasis.BlockHom k ((fixedComb D).Index U) ((fixedComb D).Index V) :=
  (TreeBasis.blockCoordinates k ((fixedComb D).Index U) ((fixedComb D).Index V)).symm.toLinearMap.comp
    (fixedCoefficients I χ τ hτ U V)

/-- Coordinates of the image of a tree pair. -/
theorem fixedTreeEvaluation_pair (U V : Word S) (p : FixedPairs I χ τ U V) :
    fixedTreeEvaluation I χ τ hτ U V (fixedPairMap I χ τ U V p) =
      TreeBasis.blockBasis k ((fixedComb D).Index U) ((fixedComb D).Index V) p := by
  apply (TreeBasis.blockCoordinates k ((fixedComb D).Index U) ((fixedComb D).Index V)).injective
  rw [TreeBasis.blockCoordinates_blockBasis]
  change (TreeBasis.blockCoordinates k _ _) ((TreeBasis.blockCoordinates k _ _).symm
    (fixedCoefficients I χ τ hτ U V _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact fixedPairImages I χ τ hτ U V p

/-- Every degree-preserving block map lifts to a diagram. -/
theorem fixedTreeEvaluation_surjective (U V : Word S) :
    Function.Surjective (fixedTreeEvaluation I χ τ hτ U V) :=
  (TreeBasis.blockCoordinates k ((fixedComb D).Index U) ((fixedComb D).Index V)).symm.surjective.comp
    (TreeBasis.evaluation_surjective (fixedPairImages I χ τ hτ U V))

end TYSemigroups.Diagram
