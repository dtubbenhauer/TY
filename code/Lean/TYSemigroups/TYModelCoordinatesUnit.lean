import TYSemigroups.CategoricalTYExistence
import TYSemigroups.TYUnitGauge
import TYSemigroups.SingletonMonoidal
import TYSemigroups.ErasedVertices

/-! The vertices with a global-unit input in the reduced additive model. -/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace TYSemigroups.TYChannels.DiagramModel
open Diagram Diagram.ErasedWord
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "W" => ErasedWord.Object D
local notation "V" => Mat_ W
local notation "K" => Mat_.embedding W
local notation "B" => simpleSum J χ (τ := τ)
local instance unitCoordinateWordmonoidal : MonoidalCategory W := monoidal J χ H
local instance unitCoordinateAdditivemonoidal : MonoidalCategory V := additiveMonoidalCategory J χ H
local instance unitCoordinateEmbeddingmonoidal : (K).Monoidal := singletonMonoidal J χ H

private theorem left_strict (U V' : ErasedWord A) (h : U=[]) :
    (singletonTensorIso J χ (ErasedWord.Object.mk (R:=D) U) ⟨V'⟩).hom ≫
      (K).map (eqToHom (show (ErasedWord.Object.mk (R:=D) (U++V')) = ⟨V'⟩ by simp [h])) =
      (eqToHom (congrArg (fun u => (K).obj (ErasedWord.Object.mk (R:=D) u)) h) ▷ (K).obj ⟨V'⟩) ≫
        (λ_ ((K).obj ⟨V'⟩)).hom := by
  subst U
  rw [monoidal_leftUnitor_eq J χ H]
  simp only [eqToHom_refl,id_whiskerRight, Category.id_comp, Functor.map_id, Category.comp_id]
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [singletonTensorIso, sumLeftUnitor, permuteIso, permuteMap]
  rfl

private theorem right_strict (U V' : ErasedWord A) (h : V'=[]) :
    (singletonTensorIso J χ (ErasedWord.Object.mk (R:=D) U) ⟨V'⟩).hom ≫
      (K).map (eqToHom (show (ErasedWord.Object.mk (R:=D) (U++V')) = ⟨U⟩ by simp [h])) =
      ((K).obj ⟨U⟩ ◁ eqToHom (congrArg (fun u => (K).obj (ErasedWord.Object.mk (R:=D) u)) h)) ≫
        (ρ_ ((K).obj ⟨U⟩)).hom := by
  subst V'
  rw [monoidal_rightUnitor_eq J χ H]
  simp only [eqToHom_refl,MonoidalCategory.whiskerLeft_id,Category.id_comp]
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [singletonTensorIso, sumRightUnitor, permuteIso, permuteMap, Mat_.comp_apply]

private theorem tensor_pair (x y : Option A) :
    singletonTensorIso J χ (ErasedWord.Object.mk (R:=D) (strand x)) ⟨strand y⟩ = pairSingletonIso J χ x y := by
  apply Iso.ext
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [singletonTensorIso,pairSingletonIso,permuteIso,permuteMap]

omit hn in
private theorem rep_cast {U V' : ErasedWord A} (h : U=V') :
    (show (ErasedWord.Object.mk (R:=D) U) ⟶ ⟨V'⟩ from
      @eqToHom (Diagram.Object D) _ _ _ (congrArg (fun S => pos D (rep S)) h)) =
      eqToHom (congrArg (ErasedWord.Object.mk (R:=D)) h) := by
  subst V'
  rfl

private theorem left_at (x : Option A) :
    simpleFusionP J χ (some 1) x (leftUnitOutput x) =
      eqToHom (unit_strand χ (τ:=τ)) ▷ B x ≫ (λ_ (B x)).hom := by
  change (pairSingletonIso J χ (some 1) x).hom ≫ (K).map (show
    (ErasedWord.Object.mk (R:=D) (strand (some (1:A)) ++ strand x)) ⟶ ⟨strand x⟩ from
    fusionVertex D (some 1) x (leftUnitOutput x)) = _
  rw [← tensor_pair, fusion_left_unit, rep_cast χ (show strand (some (1:A)) ++ strand x = strand x by simp)]
  convert left_strict χ (strand (some (1:A))) (strand x) strand_unit using 1

private theorem right_at (x : Option A) :
    simpleFusionP J χ x (some 1) (rightUnitOutput x) =
      B x ◁ eqToHom (unit_strand χ (τ:=τ)) ≫ (ρ_ (B x)).hom := by
  change (pairSingletonIso J χ x (some 1)).hom ≫ (K).map (show
    (ErasedWord.Object.mk (R:=D) (strand x ++ strand (some (1:A)))) ⟶ ⟨strand x⟩ from
    fusionVertex D x (some 1) (rightUnitOutput x)) = _
  rw [← tensor_pair, fusion_right_unit, rep_cast χ (show strand x ++ strand (some (1:A)) = strand x by simp)]
  convert right_strict χ (strand x) (strand (some (1:A))) strand_unit using 1

private theorem black_at {a b t : A} (h : a*b=t) :
    (BlackAssociator.vertex (Semigroupal.ofMonoidal V) (fun c : A => B (some c))
      (blackBlack χ) h).hom =
      simpleFusionP J χ (some a) (some b) ⟨some t,by simp [outputs,FusionRules.simple,h]⟩ := by
  subst t
  simp [BlackAssociator.vertex]
  rfl

theorem unitVertices_model :
    BlackAssociator.UnitVertices (fun a : A => B (some a)) (B none) (blackBlack χ)
      (blackRed χ) (redBlack χ) (eqToIso (unit_strand χ (τ:=τ))) where
  blackLeft a := by rw [black_at]; exact left_at χ (some a)
  blackRight a := by rw [black_at]; exact right_at χ (some a)
  redLeft := left_at χ none
  redRight := right_at χ none

theorem unitVertices_diagram :
    let M := Realization.diagram χ τ hn.out
    BlackAssociator.UnitVertices (fun a : A => M.strand (some a)) (M.strand none)
      M.blackBlack M.blackRed M.redBlack M.unit := unitVertices_model χ

end
end TYSemigroups.TYChannels.DiagramModel
