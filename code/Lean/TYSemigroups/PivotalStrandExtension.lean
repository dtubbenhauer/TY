import TYSemigroups.PivotalStrandTraces
import TYSemigroups.PivotalDoubleLinear
import TYSemigroups.LocalSimpleResolution

/-! The bidual maps specified by both strand pairings extend uniquely across
all fixed tree decompositions and all finite sums. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord
universe u
variable {A : Type u} {k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "hτ" => hn.out
local notation "I" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
local notation "S₀" => simpleSum I χ (τ := τ)
noncomputable local instance strandExtMon : MonoidalCategory C := additiveMonoidalCategory I χ hτ
noncomputable local instance strandExtRigid : RigidCategory C := groupIdealAdditiveRigid χ hτ
local instance strandExtMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive I χ hτ
local instance strandExtMonLin : MonoidalLinear k C := additiveMonoidalLinear I χ hτ

private theorem strand_natural (s t : Option A) (f : S₀ s ⟶ S₀ t) :
    (𝟭 C).map f ≫ (strandBidual χ hτ t).hom =
      (strandBidual χ hτ s).hom ≫ (Pivotal.doubleDual C).map f := by
  by_cases h : s = t
  · subst t
    obtain ⟨a,rfl⟩ := simpleSum_end_scalar χ hτ s f
    simp only [Functor.id_map, Functor.map_smul, Functor.map_id, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul]
    apply congrArg (a • ·)
    exact (Category.id_comp _).trans (by rw [(Pivotal.doubleDual C).map_id]; exact (Category.comp_id _).symm)
  · rw [simpleSum_other_zero χ hτ h f]
    simp

/-- The actual natural isomorphism induced by the strand cups and caps. -/
noncomputable def strandExtension (H : (Fintype.card A : k) * τ^2 = 1) :
    letI := additiveMonoidalCategory I χ H
    letI := groupIdealAdditiveRigid χ H
    𝟭 C ≅ Pivotal.doubleDual C := by
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨H⟩
  exact Pivotal.Resolution.extendIso (simpleResolution χ H) (strandBidual χ H) (strand_natural χ)

omit hn in
/-- Its component on a simple is the bidual comparison from the two given exact pairs. -/
@[simp] theorem strandExtension_app (H : (Fintype.card A : k) * τ^2 = 1) (t : Option A) :
    (strandExtension χ H).app (S₀ t) = strandBidual χ H t := by
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨H⟩
  exact Pivotal.Resolution.extendIso_simple (simpleResolution χ H) _ (strand_natural χ) t

/-- There is exactly one underlying natural identification with the bidual that
gives the prescribed comparison on every simple strand. -/
theorem strandExtension_unique (j : 𝟭 C ≅ Pivotal.doubleDual C)
    (h : ∀ t, j.app (S₀ t) = strandBidual χ hτ t) : j = strandExtension χ hτ := by
  apply Iso.ext
  apply Pivotal.Resolution.nat_ext (simpleResolution χ hτ)
  intro t
  exact congrArg Iso.hom ((h t).trans (strandExtension_app χ hτ t).symm)

end TYSemigroups.Diagram.ErasedWord
