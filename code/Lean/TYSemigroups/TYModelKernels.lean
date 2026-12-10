import TYSemigroups.ErasedEvaluation
import TYSemigroups.WholeGroupIdeal
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Kernels in the split TY model

In each homogeneous degree choose coordinates on the ordinary vector-space
kernel. Its inclusion and universal lift are the maps in the model. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram
universe u
instance channelKernels (L k : Type*) [Field k] : HasKernels (ChannelFamily.{u} L k) where
  has_limit {X Y} f := by
    classical
    let V (t : L) := LinearMap.ker (f t)
    let J (t : L) := ULift.{u} (Fin (Module.finrank k (V t)))
    let K : ChannelFamily.{u} L k := ⟨J⟩
    let c (t : L) : V t ≃ₗ[k] (J t → k) := ((Module.finBasis k (V t)).reindex Equiv.ulift.symm).equivFun
    let i : K ⟶ X := fun t => (V t).subtype.comp (c t).symm.toLinearMap
    have hz : i ≫ f = 0 := by
      funext t
      exact LinearMap.ext fun x => ((c t).symm x).property
    let lift {Z : ChannelFamily.{u} L k} (g : Z ⟶ X) (h : g ≫ f = 0) : Z ⟶ K :=
      fun t => (c t).toLinearMap.comp ((g t).codRestrict (V t)
        (fun x => LinearMap.congr_fun (congrFun h t) x))
    refine HasLimit.mk ⟨_,KernelFork.IsLimit.ofι i hz (@lift) ?_ ?_⟩
    · intro Z g h
      funext t
      apply LinearMap.ext
      intro x
      change (((c t).symm ((c t) ⟨g t x,_⟩)) : X.index t → k) = g t x
      rw [(c t).symm_apply_apply]
    · intro Z g h m hm
      funext t
      apply LinearMap.ext
      intro x
      apply (c t).symm.injective
      change (c t).symm (m t x) = (c t).symm ((c t) ⟨g t x,_⟩)
      rw [(c t).symm_apply_apply]
      exact Subtype.ext (LinearMap.congr_fun (congrFun hm t) x)

end TYSemigroups.Diagram

namespace TYSemigroups.TYChannels
open Diagram
/-- The actual local additive category, with its genuine empty boundary,
has kernels for arbitrary maps between finite sums of diagram words. -/
theorem modelHasKernels {A : Type u} {k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)] :
    HasKernels (Mat_ (ErasedWord.Object (globalRelations (GroupIdeal.whole A) χ τ))) := by
  let E := ErasedWord.evaluationEquivalence (GroupIdeal.whole A) χ τ hn.out
  letI : HasEqualizers (ChannelFamily.{u} (Option A) k) := Preadditive.hasEqualizers_of_hasKernels
  letI := Adjunction.hasLimitsOfShape_of_equivalence (J := WalkingParallelPair) E.functor
  infer_instance
end TYSemigroups.TYChannels
