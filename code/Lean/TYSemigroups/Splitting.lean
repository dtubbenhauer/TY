import Mathlib.Algebra.Module.BigOperators
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Splitting relations from fusion relations (Lemma 5B.7)

At a triple of strands, take the channel projections and inclusions for
each bracketing. Their orthogonality and resolution of the identity are the
two-vertex versions of (4A.3). We derive the splitting change of tree from
the *fusion* change of tree, keeping different output roots separate.
-/

namespace TYSemigroups

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {T : Type*} [Fintype T]

/-- One resolution of a word into channels over its possible root labels. -/
structure ChannelResolution (W : C) (X : T → C) (I : T → Type*) [∀ t, Fintype (I t)] where
  proj (t : T) (i : I t) : W ⟶ X t
  incl (t : T) (i : I t) : X t ⟶ W
  diagonal (t : T) (i : I t) : incl t i ≫ proj t i = 𝟙 (X t)
  offDiagonal (t : T) (i j : I t) : i ≠ j → incl t i ≫ proj t j = 0
  otherRoot (t s : T) (i : I t) (j : I s) : t ≠ s → incl t i ≫ proj s j = 0
  resolution : ∑ t, ∑ i, proj t i ≫ incl t i = 𝟙 W

namespace ChannelResolution

variable {W : C} {X : T → C} {I J : T → Type*}
variable [∀ t, Fintype (I t)] [∀ t, Fintype (J t)]
variable {k : Type*} [Semiring k] [Linear k C]

/-- Recover a map out of a root from its channel projections, including the
vanishing of all projections with a different root. -/
theorem expand (R : ChannelResolution W X J) {t : T} (f : X t ⟶ W) (c : J t → k)
    (same : ∀ j, f ≫ R.proj t j = c j • 𝟙 (X t))
    (other : ∀ s, t ≠ s → ∀ j, f ≫ R.proj s j = 0) :
    f = ∑ j, c j • R.incl t j := by
  classical
  calc
    f = f ≫ 𝟙 W := (Category.comp_id f).symm
    _ = _ := by
      rw [← R.resolution, Preadditive.comp_sum, Finset.sum_eq_single t]
      · simp only [Preadditive.comp_sum, ← Category.assoc, same, Linear.smul_comp, Category.id_comp]
      · intro s _ hst
        simp [Preadditive.comp_sum, ← Category.assoc, other s hst.symm]
      · simp

/-- Multiplying the imposed fusion relation (coefficients G = F⁻¹) by F
recovers the opposite fusion relation. -/
theorem reverse_fusion (L : ChannelResolution W X I) (R : ChannelResolution W X J)
    (F : (t : T) → Matrix (J t) (I t) k) (G : (t : T) → Matrix (I t) (J t) k)
    [∀ t, DecidableEq (J t)] (hFG : ∀ t, F t * G t = 1)
    (fusion : ∀ t i, L.proj t i = ∑ j, G t i j • R.proj t j) (t : T) (j : J t) :
    R.proj t j = ∑ i, F t j i • L.proj t i := by
  classical
  simp_rw [fusion, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply]
  rw [hFG]
  simp [Matrix.one_apply, ite_smul]

/-- The splitting move has coefficients F, derived from fusion with G.
This applies simultaneously to every row and column of every root block. -/
theorem splitting_of_fusion (L : ChannelResolution W X I) (R : ChannelResolution W X J)
    (F : (t : T) → Matrix (J t) (I t) k) (G : (t : T) → Matrix (I t) (J t) k)
    [∀ t, DecidableEq (J t)] (hFG : ∀ t, F t * G t = 1)
    (fusion : ∀ t i, L.proj t i = ∑ j, G t i j • R.proj t j) (t : T) (i : I t) :
    L.incl t i = ∑ j, F t j i • R.incl t j := by
  classical
  apply R.expand
  · intro j
    rw [reverse_fusion L R F G hFG fusion t j, Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp [L.diagonal]
    · intro e _ hei
      simp [L.offDiagonal t i e hei.symm]
    · simp
  · intro s hts j
    rw [reverse_fusion L R F G hFG fusion s j]
    simp [Preadditive.comp_sum, L.otherRoot t s i _ hts]

end ChannelResolution
end TYSemigroups
