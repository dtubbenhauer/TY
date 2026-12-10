import TYSemigroups.TYAdditiveRealization
import TYSemigroups.TYChannelCoefficients

/-! # Comparing fusion trees of two TY realizations
The recoupling on a triple of strands is detected by composing with all
right-comb projections. These include the zero maps for forbidden paths.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v
variable {A : Type u} {k : Type v} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k)

abbrev channelProj := proj M.strand M.blackBlack M.blackRed M.redBlack M.redSquare
abbrev channelIncl := incl M.strand M.blackBlack M.blackRed M.redBlack M.redSquare
abbrev associatorTable := raw (k:=k) M.strand M.blackBlack M.blackRed M.redBlack M.redSquare M.labels
local notation "P" => channelProj M
local notation "I" => channelIncl M
local notation "T" => M.strand
private abbrev assocFunctor := (M.additiveEquivalence N).functor
local notation "F" => assocFunctor M N

theorem recouple (a b c t j : Option A) :
    (α_ (T a) (T b) (T c)).hom ≫ T a ◁ P b c j ≫ P a j t =
    ∑ e, (associatorTable M).entry a b c t e j • ((P a b e ▷ T c) ≫ P e c t) := by
  simp only [associatorTable, raw_entry]
  exact ChannelAssociator.fusion_change (k:=k) _ _ _ (resolve _ _ _ _ _) M.labels a b c t j

theorem ext_fusionRight {W : N.C} (a b c : Option A)
    {f g : W ⟶ (F).obj (T a ⊗ (T b ⊗ T c))}
    (h : ∀ j t : Option A,
      f ≫ (F).map (T a ◁ P b c j ≫ P a j t) =
        g ≫ (F).map (T a ◁ P b c j ≫ P a j t)) : f = g := by
  let Q (j t : Option A) := T a ◁ P b c j ≫ P a j t
  let J (j t : Option A) := I a j t ≫ T a ◁ I b c j
  have h1 : ∑ j, ∑ t, Q j t ≫ J j t = 𝟙 _ := by
    calc
      _ = ∑ j, (T a ◁ P b c j) ≫ (∑ t, P a j t ≫ I a j t) ≫ (T a ◁ I b c j) := by
        simp [Q, J, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = _ := by
        simp_rw [channelProj, channelIncl, resolve, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp]
        rw [← whiskerLeft_sum, resolve, MonoidalCategory.whiskerLeft_id]
  have he (v : W ⟶ (F).obj (T a ⊗ (T b ⊗ T c))) :
      v = ∑ j, ∑ t, (v ≫ (F).map (Q j t)) ≫ (F).map (J j t) := by
    simp_rw [Category.assoc, ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum]
    rw [h1, (F).map_id, Category.comp_id]
  rw [he f, he g]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
    congrArg (· ≫ (F).map (J j t)) (h j t)
end
end TYSemigroups.TYChannels.Realization
