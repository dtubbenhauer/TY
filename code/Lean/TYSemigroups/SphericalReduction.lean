import TYSemigroups.PivotalTrace
import TYSemigroups.PivotalDoubleFunctor
import TYSemigroups.ErasedMonoidalLinear
import TYSemigroups.ErasedTreePairs
import TYSemigroups.LocalSimpleResolution
import TYSemigroups.LocalRigidity

/-! For a category with resolutions of the identity, a linear cyclic closure
is determined by its restrictions to the summands. For local TY diagrams
apply this first to finite sums and then to the fixed splitting trees. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.PivotalTrace

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] (k : Type*) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (j : 𝟭 C ≅ Pivotal.doubleDual C)

def SphericalAt (X : C) : Prop :=
  ∀ f : X ⟶ X, right (j.app X) f = left (j.app X) f

include k in
/-- A finite resolution reduces the two traces of an arbitrary coupon to
their values on its diagonal blocks. -/
theorem sphericalAt_of_resolution {X : C} {ι : Type*} [Fintype ι] (Y : ι → C)
    (p : ∀ i, X ⟶ Y i) (u : ∀ i, Y i ⟶ X) (h : ∑ i, p i ≫ u i = 𝟙 X)
    (hy : ∀ i, SphericalAt j (Y i)) : SphericalAt j X := by
  intro f
  have sum : ∑ i, (f ≫ p i) ≫ u i = f := by
    simp [Category.assoc, ← Preadditive.comp_sum, h]
  change rightLinear (R := k) (j.app X) f = leftLinear (R := k) (j.app X) f
  rw [← sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change right (j.app X) ((f ≫ p i) ≫ u i) = left (j.app X) ((f ≫ p i) ≫ u i)
  rw [right_cyclic _ (j.app (Y i)) _ _ (j.hom.naturality (f ≫ p i)),
    left_cyclic _ (j.app (Y i)) _ _ (j.hom.naturality (u i))]
  exact hy i _

include k in
theorem sphericalAt_of_scalar_end (X : C) (h : ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X)
    (hd : right (j.app X) (𝟙 X) = left (j.app X) (𝟙 X)) : SphericalAt j X := by
  intro f
  obtain ⟨a,rfl⟩ := h f
  change rightLinear (R := k) _ _ = leftLinear (R := k) _ _
  rw [map_smul, map_smul]
  exact congrArg (a • ·) hd

end TYSemigroups.PivotalTrace

namespace TYSemigroups.Diagram.ErasedWord
open PivotalTrace CategoryTheory.Limits

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "I" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "J" => Mat_.embedding (Object D)
local notation "C" => Mat_ (Object D)
local notation "T" => fixedComb D
noncomputable local instance sphericalReductionMonoidalCategory : MonoidalCategory C := additiveMonoidalCategory I χ hn.out
noncomputable local instance sphericalReductionRigidCategory : RigidCategory C := groupIdealAdditiveRigid χ hn.out
local instance sphericalReductionMonoidalPreadditive : MonoidalPreadditive C := additiveMonoidalPreadditive I χ hn.out
local instance sphericalReductionMonoidalLinear : MonoidalLinear k C := additiveMonoidalLinear I χ hn.out
attribute [local instance] CombFamily.finiteIndex

theorem simpleEnd_isScalar (t : Option A) (f : (J).obj ⟨strand t⟩ ⟶ (J).obj ⟨strand t⟩) :
    ∃ a : k, f = a • 𝟙 _ :=
  simpleSum_end_scalar χ hn.out t f

theorem strand_resolution (X : Object D) :
    ∑ t, ∑ a : (T).Index (rep X.word) t,
      (J).map (rootProjection I χ τ X.word t a) ≫ (J).map (rootInclusion I χ τ X.word t a) =
        𝟙 ((J).obj X) := by
  simpa only [wordResolution, Fintype.sum_sigma] using (wordResolution χ hn.out X).complete

/-- For the chosen local rigid structure, equality of the two categorical
dimensions at the simple strands implies equality of both closures on
every endomorphism of every finite sum of words. -/
theorem spherical_of_simple_dimensions
    (j : 𝟭 C ≅ Pivotal.doubleDual C)
    (hd : ∀ t, let X := (J).obj ⟨strand t⟩
      right (j.app X) (𝟙 X) = left (j.app X) (𝟙 X))
    (M : C) : SphericalAt j M := by
  let r := simpleResolution χ hn.out M
  exact sphericalAt_of_resolution k j _ r.proj r.incl r.complete
    (fun i => sphericalAt_of_scalar_end k j _ (simpleEnd_isScalar χ (r.root i)) (hd _))

end TYSemigroups.Diagram.ErasedWord
