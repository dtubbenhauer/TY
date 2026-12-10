import TYSemigroups.TYChannels
import TYSemigroups.ChannelPentagon
import TYSemigroups.RecouplingPathRows

/-! # Categorical TY entries satisfy the full four-label component pentagon

The input consists of the binary fusion isomorphisms and a labelled red-square
biproduct. Inactive internal vertices are zero. This removes even the source
admissibility restriction on the component equation. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
open VertexGauge.RawCoefficients
noncomputable section
variable {G C k : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k]
  [Category C] [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (X : Option G → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
  [HasBiproduct (fun a : G => X (some a))]
  (v : ∀ a b : G, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
  (L : ∀ a : G, X (some a) ⊗ X none ≅ X none)
  (R : ∀ a : G, X none ⊗ X (some a) ≅ X none)
  (sq : X none ⊗ X none ≅ ⨁ fun a : G => X (some a))
local notation "P" => proj X v L R sq
local notation "I" => incl X v L R sq
local notation "F" => ChannelAssociator.entry (k:=k) X P I

omit [MonoidalLinear k C] [Fintype G] in
theorem entry_zero (a b c t e j : Option G)
    (h : ¬(admissible a b e ∧ admissible e c t ∧ admissible b c j ∧ admissible a j t)) :
    F a b c t e j = 0 := by
  apply smul_left_injective k (id_nonzero (X t))
  change F a b c t e j • 𝟙 (X t) = (0:k) • 𝟙 (X t)
  rw [ChannelAssociator.entry_eq,zero_smul]
  by_cases he : admissible a b e
  · by_cases het : admissible e c t
    · by_cases hj : admissible b c j
      · have ht : ¬admissible a j t := fun h' => h ⟨he,het,hj,h'⟩
        simp [ChannelAssociator.fusionRight,proj_zero X v L R sq ht]
      · simp [ChannelAssociator.fusionRight,proj_zero X v L R sq hj]
    · simp [ChannelAssociator.splittingLeft,incl_zero X v L R sq het]
  · simp [ChannelAssociator.splittingLeft,incl_zero X v L R sq he]

variable (dist : ∀ {a b}, (X a ≅ X b) → a = b)
include dist in
/-- Cubic–quadratic equality for the actual associator, summed over all
intermediate simple labels, including when some boundary channel is absent. -/
theorem component_all (a b c d e f j l out : Option G) :
    (∑ h, F b c d l h j * F a h d out f l * F a b c f e h) =
      F a b j out e l * F e c d out f j := by
  by_cases he : admissible a b e
  · by_cases hf : admissible e c f
    · by_cases ht : admissible f d out
      · exact ChannelAssociator.component_pentagon (k:=k) X P I dist
          (resolve X v L R sq) admissible
          (fun _ _ _ h => same X v L R sq h) (different X v L R sq)
          a b c d e f j l out he hf ht
      · have hz (h) : F a h d out f l = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [ht])
        have hr : F e c d out f j = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [ht])
        simp [hz,hr]
    · have hz (h) : F a b c f e h = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [hf])
      have hr : F e c d out f j = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [hf])
      simp [hz,hr]
  · have hz (h) : F a b c f e h = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [he])
    have hr : F a b j out e l = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [he])
    simp [hz,hr]

include dist in
/-- Component equation (4B.2) with the paper's middle-channel sum. -/
theorem component (a b c d e f j l out : Option G) :
    sumMiddle b c (fun h => F b c d l h j * F a h d out f l * F a b c f e h) =
      F a b j out e l * F e c d out f j := by
  rw [sumMiddle_eq_sum]
  · exact component_all X v L R sq dist a b c d e f j l out
  · intro h hn
    have hz : F b c d l h j = 0 := entry_zero X v L R sq _ _ _ _ _ _ (by simp [hn])
    simp [hz]

end
end TYSemigroups.TYChannels
