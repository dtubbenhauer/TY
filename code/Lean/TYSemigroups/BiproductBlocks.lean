import TYSemigroups.GlobalRule
import TYSemigroups.TreeResolution

/-!
# Dimension of a Hom-space between split objects

This is (5D.4) on the categorical target side, for actual finite biproducts
of nonisomorphic simple objects. It uses Schur's lemma over the paper's
algebraically closed field. The source presentation plays no role.
-/

namespace TYSemigroups

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
variable (k : Type*) [Field k] [Linear k C]

/-- Restrict a map out of a biproduct to each of its summands. -/
noncomputable def biproductHomEquiv {J : Type*} [Finite J] (X : J → C) (Y : C) :
    (⨁ X ⟶ Y) ≃ₗ[k] ((j : J) → (X j ⟶ Y)) where
  toFun f j := biproduct.ι X j ≫ f
  invFun := biproduct.desc
  left_inv f := by apply biproduct.hom_ext'; intro j; simp
  right_inv v := by funext j; simp
  map_add' f g := by funext j; exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' r g := by funext j; exact Linear.comp_smul _ _ _ _ _ _

/-- Expansion of a biproduct lift for an index in any universe. -/
private theorem lift_eq_sum {J : Type*} [Fintype J] {Y : J → C} {W : C}
    (g : ∀ j, W ⟶ Y j) : biproduct.lift g = ∑ j, g j ≫ biproduct.ι Y j := by
  classical
  apply biproduct.hom_ext
  intro j
  rw [biproduct.lift_π, Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Category.assoc, biproduct.ι_π_ne _ hij]
  · simp

/-- Orthogonal inclusions and projections resolving an identity exhibit a biproduct. -/
noncomputable def ChannelResolution.biproductIso {L : Type*} [Fintype L]
    {W : C} {X : L → C} {I : L → Type*} [∀ t, Fintype (I t)]
    (R : ChannelResolution W X I) : W ≅ ⨁ fun p : Σ t, I t => X p.1 where
  hom := biproduct.lift (fun p => R.proj p.1 p.2)
  inv := biproduct.desc (fun p => R.incl p.1 p.2)
  hom_inv_id := by
    classical
    rw [lift_eq_sum, Preadditive.sum_comp, Fintype.sum_sigma]
    simpa only [Category.assoc, biproduct.ι_desc] using R.resolution
  inv_hom_id := by
    classical
    apply biproduct.hom_ext'
    rintro ⟨t, i⟩
    apply biproduct.hom_ext
    rintro ⟨s, j⟩
    simp only [biproduct.ι_desc_assoc, Category.id_comp, Category.assoc, biproduct.lift_π,
      Category.comp_id]
    by_cases ht : t = s
    · subst s
      by_cases hi : i = j
      · subst j
        simp [R.diagonal]
      · rw [R.offDiagonal t i j hi, biproduct.ι_π_ne]
        simpa using hi
    · rw [R.otherRoot _ _ _ _ ht, biproduct.ι_π_ne]
      intro he
      exact ht (congrArg Sigma.fst he)

variable [HasKernels C] [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {L : Type*} [Fintype L]
variable (X : L → C) [∀ t, Simple (X t)]

/-- Each source and target copy of the same simple contributes one dimension.
Different-root entries vanish. -/
theorem finrank_hom_biproducts (separates : ∀ {t s}, (X t ≅ X s) → t = s)
    (U V : L → Type*) [∀ t, Fintype (U t)] [∀ t, Fintype (V t)] :
    Module.finrank k ((⨁ fun p : Σ t, U t => X p.1) ⟶ (⨁ fun q : Σ t, V t => X q.1)) =
      ∑ t, Fintype.card (U t) * Fintype.card (V t) := by
  classical
  have oneRoot (t : L) :
      Module.finrank k (X t ⟶ ⨁ fun q : Σ s, V s => X q.1) = Fintype.card (V t) := by
    rw [(homBiproductEquiv k (X t) (fun q : Σ s, V s => X q.1)).finrank_eq,
      Module.finrank_pi_fintype, Fintype.sum_sigma]
    have byLabel (s : L) : (∑ _ : V s, Module.finrank k (X t ⟶ X s)) =
        if s = t then Fintype.card (V t) else 0 := by
      by_cases hs : s = t
      · subst s
        simp [finrank_endomorphism_simple_eq_one k]
      · have hz := finrank_hom_simple_simple_eq_zero_of_not_iso k
            (X := X t) (Y := X s) (fun e => hs (separates e).symm)
        simp [hs, hz]
    simp_rw [byLabel]
    simp
  rw [(biproductHomEquiv k (fun p : Σ t, U t => X p.1) _).finrank_eq,
    Module.finrank_pi_fintype, Fintype.sum_sigma]
  simp [oneRoot]

/-- The target Hom-space dimension directly for a pair of channel resolutions. -/
theorem ChannelResolution.finrank_hom {W Z : C} {U V : L → Type*}
    [∀ t, Fintype (U t)] [∀ t, Fintype (V t)]
    (R : ChannelResolution W X U) (R' : ChannelResolution Z X V)
    (separates : ∀ {t s}, (X t ≅ X s) → t = s) :
    Module.finrank k (W ⟶ Z) = ∑ t, Fintype.card (U t) * Fintype.card (V t) := by
  rw [(Linear.homCongr k R.biproductIso R'.biproductIso).finrank_eq]
  exact finrank_hom_biproducts k X separates U V

/-- For two fixed trees, one can use the unsorted labellings from
`FusionTree.treeSplitting` directly and count their root fibers. -/
theorem Splitting.finrank_hom_byRoot [DecidableEq L] {I J : Type*} [Fintype I] [Fintype J]
    {W Z : C} (r : I → L) (s : J → L) (R : Splitting W (fun i => X (r i)))
    (R' : Splitting Z (fun j => X (s j))) (separates : ∀ {t s}, (X t ≅ X s) → t = s) :
    Module.finrank k (W ⟶ Z) =
      ∑ t, Fintype.card {i // r i = t} * Fintype.card {j // s j = t} :=
  ChannelResolution.finrank_hom k X (R.byRoot r X) (R'.byRoot s X) separates

end TYSemigroups
