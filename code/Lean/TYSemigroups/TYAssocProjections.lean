import TYSemigroups.TYAssocChannels

/-! # The simple tensor comparison on every fusion projection
At the red square the comparison uses preservation of the product, so its
component on each black label is the designated strand isomorphism.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v
variable {A : Type u} {k : Type v} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k)
private abbrev assocFunctor := (M.additiveEquivalence N).functor
local notation "F" => assocFunctor M N
local notation "s" => M.preservesStrand N

@[reassoc]
private theorem product_inv_map_pi (a : A) :
    (PreservesProduct.iso F (fun x : A => M.strand (some x))).inv ≫
      (F).map (Pi.π (fun x : A => M.strand (some x)) a) =
    Pi.π (fun x : A => (F).obj (M.strand (some x))) a := by
  rw [Iso.inv_comp_eq]
  simp

theorem binaryComparison_projection (a b t : Option A) :
    (M.binaryComparison N a b).hom ≫ (F).map (M.channelProj a b t) ≫ (s t).hom =
    ((s a).hom ⊗ (s b).hom) ≫ N.channelProj a b t := by
  classical
  cases a with
  | some a =>
    cases b with
    | some b =>
      by_cases ht : some (a*b) = t
      · subst t
        simp [binaryComparison,channelProj,proj, ← Functor.map_comp_assoc]
      · simp [channelProj,proj,singleProj, ht]
    | none =>
      by_cases ht : t = none
      · subst t
        simp [binaryComparison,channelProj,proj, ← Functor.map_comp_assoc]
      · simp [channelProj,proj,singleProj, Ne.symm ht]
  | none =>
    cases b with
    | some b =>
      by_cases ht : t = none
      · subst t
        simp [binaryComparison,channelProj,proj, ← Functor.map_comp_assoc]
      · simp [channelProj,proj,singleProj, Ne.symm ht]
    | none =>
      cases t with
      | none => simp [channelProj,proj]
      | some t =>
        simp only [binaryComparison,channelProj,proj,Iso.trans_hom,tensorIso_hom,
          Iso.symm_hom,Functor.mapIso_hom,biproduct.mapIso_hom,Category.assoc,
          ← Functor.map_comp_assoc,Iso.inv_hom_id_assoc,biproduct.isoProduct_inv,
          biproduct.lift_π,product_inv_map_pi_assoc,biproduct.isoProduct_hom,
          limit.lift_π_assoc,Fan.mk_π_app,biproduct.map_π_assoc,Iso.inv_hom_id,
          Category.comp_id]
end
end TYSemigroups.TYChannels.Realization
