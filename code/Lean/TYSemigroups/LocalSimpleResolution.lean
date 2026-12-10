import TYSemigroups.PivotalResolution
import TYSemigroups.ErasedTreePairs
import TYSemigroups.AmbientRigidityCriterion
import TYSemigroups.RedCellColumns

/-! Resolve each finite sum of reduced local words into its simple channels. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.ErasedWord
universe u
variable {A : Type u} {k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "I" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "J" => Mat_.embedding (Object D)
local notation "C" => Mat_ (Object D)
local notation "S₀" => simpleSum I χ (τ := τ)
local notation "T" => fixedComb D
attribute [local instance] CombFamily.finiteIndex

noncomputable def wordResolution (X : Object D) : Pivotal.Resolution S₀ ((J).obj X) where
  Index := Σ t, (T).Index (rep X.word) t
  root i := i.1
  proj i := (J).map (rootProjection I χ τ X.word i.1 i.2)
  incl i := (J).map (rootInclusion I χ τ X.word i.1 i.2)
  complete := by
    have h (t) (a : (T).Index (rep X.word) t) :
        compQ D (rootProjection I χ τ X.word t a) (rootInclusion I χ τ X.word t a) =
          compQ D ((T).P a) ((T).J a) := by
      let i : FixedPairs I χ τ (rep X.word) (rep X.word) := ⟨t, a, a⟩
      exact (treeBasis_apply I χ τ hτ X.word X.word i).symm.trans
        (fixedTreeBasis_apply I χ τ hτ _ _ i)
    rw [Fintype.sum_sigma, ← (J).map_id]
    simp_rw [← Functor.map_comp, ← Functor.map_sum]
    apply congrArg (J).map
    change ∑ t, ∑ a : (T).Index (rep X.word) t,
      compQ D (rootProjection I χ τ X.word t a) (rootInclusion I χ τ X.word t a) = _
    simp_rw [h]
    exact (T).complete _

/-- Fixed tree resolutions on each summand of an arbitrary matrix object. -/
noncomputable def simpleResolution (M : C) : Pivotal.Resolution S₀ M := by
  let e := Mat_.isoBiproductEmbedding M
  let W i := wordResolution χ hτ (M.X i)
  let Y := fun i => (J).obj (M.X i)
  refine {
    Index := Σ i, (W i).Index
    root := fun i => (W i.1).root i.2
    proj := fun i => e.hom ≫ biproduct.π Y i.1 ≫ (W i.1).proj i.2
    incl := fun i => (W i.1).incl i.2 ≫ biproduct.ι Y i.1 ≫ e.inv
    complete := ?_ }
  rw [Fintype.sum_sigma]
  have re s (i : (W s).Index) :
      (e.hom ≫ biproduct.π Y s ≫ (W s).proj i) ≫ (W s).incl i ≫ biproduct.ι Y s ≫ e.inv =
        e.hom ≫ (biproduct.π Y s ≫ ((W s).proj i ≫ (W s).incl i) ≫ biproduct.ι Y s) ≫ e.inv := by simp
  simp_rw [re]
  have inner (s : M.ι) : (∑ i, e.hom ≫ (biproduct.π Y s ≫ ((W s).proj i ≫ (W s).incl i) ≫ biproduct.ι Y s) ≫ e.inv) =
      e.hom ≫ (biproduct.π Y s ≫ biproduct.ι Y s) ≫ e.inv := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, (W s).complete, Category.id_comp]
  simp_rw [inner]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]

include hτ in
theorem simpleSum_end_scalar (t : Option A) (f : S₀ t ⟶ S₀ t) : ∃ c : k, f = c • 𝟙 _ := by
  suffices hs : ∀ g : Diagram.Hom D (rep (strand t)) (rep (strand t)), ∃ a : k,
      g = a • ofRaw D (Raw.id _) by
    obtain ⟨a, ha⟩ := hs (f PUnit.unit PUnit.unit)
    refine ⟨a,?_⟩
    apply Mat_.hom_ext
    rintro ⟨⟩ ⟨⟩
    change _ = a • (𝟙 (S₀ t)) PUnit.unit PUnit.unit
    rw [Mat_.id_apply_self]
    exact ha
  rw [rep_strand]
  intro g
  let e := RedCells.rootEndEquiv I χ τ hτ t
  exact ⟨e g, by rw [← RedCells.rootEndEquiv_symm_apply]; exact (e.symm_apply_apply g).symm⟩

include hτ in
theorem simpleSum_other_zero {s t : Option A} (h : s ≠ t) (f : S₀ s ⟶ S₀ t) : f = 0 := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  suffices H : ∀ g : Diagram.Hom D (rep (strand s)) (rep (strand t)), g = 0 from H _
  rw [rep_strand, rep_strand]
  intro g
  let b := fixedTreeBasis I χ τ hτ (.one s) (.one t)
  apply b.repr.injective
  ext i
  rcases i with ⟨r, i, j⟩
  change FusionProjection I (.of s) r at i
  change FusionProjection I (.of t) r at j
  cases i
  cases j
  exact (h rfl).elim

end TYSemigroups.Diagram.ErasedWord
