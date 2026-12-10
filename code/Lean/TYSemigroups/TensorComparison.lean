import TYSemigroups.ChannelTensor
import TYSemigroups.FixedComb
import TYSemigroups.TreeChangeBasis

/-!
# Comparing the fused multiplicity spaces with the concatenated word

At a fixed output, a summand in the tensor product is specified by two child
roots, their chosen copies, and an allowed vertex to the output. These are
exactly the labellings of the graft of the two combs. Change of bracketing
then identifies their coefficient space with that of the chosen comb for
the concatenated word.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

/-- A copy in the tensor product multiplicity space with total root `t`. -/
abbrev TensorChannel (U V : Word S) (t : Option S) :=
  FusionCopies I (FusionProjection I U.leftComb) (FusionProjection I V.leftComb) t

/-- Index identification before changing the bracketing. -/
def graftedChannelEquiv (U V : Word S) (t : Option S) :
    TensorChannel I U V t ≃ FusionProjection I (.mul U.leftComb V.leftComb) t where
  toFun c := .join c.leftTree c.rightTree ⟨t, c.allowed⟩
  invFun d := by
    cases d with
    | join p q z => exact ⟨_,_,p,q,z.property⟩
  left_inv c := by cases c; rfl
  right_inv d := by cases d; rfl

omit [Semigroup S] in
theorem graftBoundary (U V : Word S) :
    fusionWord (.mul U.leftComb V.leftComb) = fusionWord (U.append V).leftComb := by
  simp [fusionWord]

local notation "D" => globalRelations I χ τ

/-- The tensor comparison on each multiplicity space, in splitting coordinates. -/
noncomputable def tensorComparison (U V : Word S) (t : Option S) :
    (TensorChannel I U V t →₀ k) ≃ₗ[k] (FusionProjection I (U.append V).leftComb t →₀ k) :=
  (Finsupp.domLCongr (graftedChannelEquiv I U V t)).trans
    (FusionProjection.changeSplittingCoordinates I χ hτ (graftBoundary U V) t)

/-- The target comb expands the actual diagram that splits the root at its
vertex and then includes the two specified child copies. -/
theorem tensorComparison_generator (U V : Word S) (t : Option S) (c : TensorChannel I U V t) :
    (((FusionProjection.inclusionBasis I χ hτ (U.append V).leftComb t).repr.symm
      (tensorComparison I χ hτ U V t (Finsupp.single c 1))) :
        Hom D (.one t) (fusionWord (U.append V).leftComb)) =
    castQ rfl (graftBoundary U V) (compQ D
      (ofRaw D (Raw.incl c.leftRoot c.rightRoot ⟨t,c.allowed⟩))
      (tensorQ D (c.leftTree.includeTree D) (c.rightTree.includeTree D))) := by
  rw [tensorComparison, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact FusionProjection.changeSplittingCoordinates_realizes I χ hτ (graftBoundary U V)
    (graftedChannelEquiv I U V t c)

/-- The corresponding comparison on projection coordinates. -/
noncomputable def tensorProjectionComparison (U V : Word S) (t : Option S) :
    (TensorChannel I U V t →₀ k) ≃ₗ[k] (FusionProjection I (U.append V).leftComb t →₀ k) :=
  (Finsupp.domLCongr (graftedChannelEquiv I U V t)).trans
    (FusionProjection.changeCoordinates I χ hτ (graftBoundary U V) t)

theorem tensorProjectionComparison_generator (U V : Word S) (t : Option S) (c : TensorChannel I U V t) :
    (((FusionProjection.projectionBasis I χ hτ (U.append V).leftComb t).repr.symm
      (tensorProjectionComparison I χ hτ U V t (Finsupp.single c 1))) :
        Hom D (fusionWord (U.append V).leftComb) (.one t)) =
    castQ (graftBoundary U V) rfl (compQ D
      (tensorQ D (c.leftTree.project D) (c.rightTree.project D))
      (ofRaw D (Raw.proj c.leftRoot c.rightRoot ⟨t,c.allowed⟩))) := by
  rw [tensorProjectionComparison, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact FusionProjection.changeCoordinates_realizes I χ hτ (graftBoundary U V)
    (graftedChannelEquiv I U V t c)

end TYSemigroups.Diagram
