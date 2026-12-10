import TYSemigroups.ChannelAssociatorExtraction

/-! # Nonvanishing of a one-channel associator entry
If the source tree has just one channel and the target projection splits,
the row of the associator consists of a single nonzero scalar. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.ChannelAssociator
noncomputable section
variable {L C k : Type*} [Fintype L] [Field k] [IsAlgClosed k] [Category C]
    [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C] [MonoidalPreadditive C]
    (X : L → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    (p : ∀ a b t, X a ⊗ X b ⟶ X t) (i : ∀ a b t, X t ⟶ X a ⊗ X b)
    (resolve : ∀ a b, ∑ t, p a b t ≫ i a b t = 𝟙 (X a ⊗ X b))
    (separates : ∀ {a b}, (X a ≅ X b) → a = b)

include resolve separates in
theorem entry_ne_zero_of_unique (a b c t e j : L)
    (hL : ∀ u, u ≠ e → fusionLeft X p a b c t u = 0)
    (hR : ∃ g : X t ⟶ X a ⊗ (X b ⊗ X c), g ≫ fusionRight X p a b c t j = 𝟙 _) :
    entry (k:=k) X p i a b c t e j ≠ 0 := by
  classical
  intro hz
  have h := fusion_change X p i resolve separates a b c t j (k:=k)
  change (α_ _ _ _).hom ≫ fusionRight X p a b c t j =
    ∑ u, entry (k:=k) X p i a b c t u j • fusionLeft X p a b c t u at h
  rw [Finset.sum_eq_single e, hz, zero_smul] at h
  · have h0 : fusionRight X p a b c t j = 0 := (cancel_epi (α_ _ _ _).hom).mp (by simpa using h)
    obtain ⟨g,hg⟩ := hR
    exact id_nonzero (X t) (by simpa [h0] using hg.symm)
  · intro u _ hne; rw [hL u hne, smul_zero]
  · simp
end
end TYSemigroups.ChannelAssociator
