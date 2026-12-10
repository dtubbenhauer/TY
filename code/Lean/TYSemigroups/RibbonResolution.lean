import TYSemigroups.AmbientRibbonResolution
import TYSemigroups.PivotalDoubleLinear
import TYSemigroups.ErasedMonoidalLinear

/-! A natural endomorphism in a linear rigid category respects right duals
when every object resolves into self-dual simples. We apply this to the
actual choices of right dual on sums of reduced TY words. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [MonoidalPreadditive C]

private def mateAdd {X Y : C} : (X ⟶ Y) →+ (Yᘁ ⟶ Xᘁ) :=
  AddMonoidHom.mk' (fun f => fᘁ) mate_add

/-- Dual compatibility of a natural endomorphism can be checked on a
resolution of the identity. -/
theorem ribbon_of_resolution {L : Type*} {S : L → C} (θ : 𝟭 C ⟶ 𝟭 C)
    {X : C} (r : Resolution S X)
    (hs : ∀ t, θ.app ((S t)ᘁ) = (θ.app (S t))ᘁ) :
    θ.app (Xᘁ) = (θ.app X)ᘁ := by
  have total : ∑ i, (r.incl i)ᘁ ≫ (r.proj i)ᘁ = 𝟙 (Xᘁ) := by
    have h := congrArg (mateAdd (X := X) (Y := X)) r.complete
    simpa only [map_sum, mateAdd, AddMonoidHom.mk'_apply, comp_rightAdjointMate,
      rightAdjointMate_id] using h
  have onProj (i) : (r.proj i)ᘁ ≫ θ.app (Xᘁ) = (r.proj i)ᘁ ≫ (θ.app X)ᘁ := by
    change (𝟭 C).map ((r.proj i)ᘁ) ≫ θ.app (Xᘁ) = _
    rw [θ.naturality, hs]
    have h := congrArg (mateAdd (X := X) (Y := S (r.root i))) (θ.naturality (r.proj i))
    simpa only [Functor.id_map, mateAdd, AddMonoidHom.mk'_apply, comp_rightAdjointMate] using h
  calc
    _ = (∑ i, (r.incl i)ᘁ ≫ (r.proj i)ᘁ) ≫ θ.app (Xᘁ) := by rw [total,Category.id_comp]
    _ = (∑ i, (r.incl i)ᘁ ≫ (r.proj i)ᘁ) ≫ (θ.app X)ᘁ := by
      simp only [Preadditive.sum_comp, Category.assoc, onProj]
    _ = _ := by rw [total,Category.id_comp]

end TYSemigroups.Pivotal

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum I χ (τ := τ)

omit [Fintype A] [Fintype S] in
private theorem reversed_strand_self (h : Function.Surjective I.incl)
    (ha : ∀ a : A, a*a=1) (t : Option S) :
    reversedWord (inverseStrand I) (strand t) = strand t := by
  by_cases ht : t = some 1
  · subst t
    simp [reversedWord]
  · rw [strand_nonunit ht, reversedWord_cons]
    change inverseStrand I ⟨t,ht⟩ = _
    rw [← strand_nonunit ht]
    unfold inverseStrand
    congr 1
    cases t with
    | none => rfl
    | some s =>
      obtain ⟨a,rfl⟩ := h s
      change some (I.incl ((I.retraction (I.incl a))⁻¹)) = some (I.incl a)
      rw [I.retraction_incl, inv_eq_of_mul_eq_one_right (ha a)]

/-- Any natural endomorphism on the full-ideal category is ribbon-compatible
with its actual chosen duality if the black strands have exponent dividing two.
This includes every balancing of a fixed ambient braiding. -/
theorem fullIdeal_twist_rightDual (h : Function.Surjective I.incl)
    (ha : ∀ a : A, a*a=1) (θ : 𝟭 C ⟶ 𝟭 C) (M : C) :
    letI := additiveMonoidalCategory I χ H
    letI := fullIdealAdditiveRigid I χ H h
    θ.app (Mᘁ) = (θ.app M)ᘁ := by
  letI := additiveMonoidalCategory I χ H
  letI := additiveMonoidalPreadditive I χ H
  letI := additiveMonoidalLinear I χ H
  letI := fullIdealAdditiveRigid I χ H h
  apply Pivotal.ribbon_of_resolution θ (ambientSimpleResolution I χ H M)
  intro t
  obtain ⟨z,hz⟩ := ambientSimpleEnd_isScalar I χ H t (θ.app (B t))
  have obj : (B t)ᘁ = B t :=
    congrArg (fun w : ErasedWord S => (Mat_.embedding (Object D)).obj ⟨w⟩)
      (reversed_strand_self I h ha t)
  calc
    θ.app ((B t)ᘁ) = z • 𝟙 ((B t)ᘁ) := by rw [obj]; exact hz
    _ = (z • 𝟙 (B t))ᘁ := by
      rw [Pivotal.mate_smul k z (𝟙 (B t)), @rightAdjointMate_id C _ _ (B t) _]
    _ = (θ.app (B t))ᘁ := congrArg (fun f : B t ⟶ B t => fᘁ) hz.symm

/-- The duality on the local ideal uses e as its tensor unit. -/
theorem local_twist_rightDual (ha : ∀ a : A, a*a=1)
    (θ : 𝟭 (Mat_ (Object (globalRelations (GroupIdeal.whole A) χ τ))) ⟶ 𝟭 _) (M) :
    letI := additiveMonoidalCategory (GroupIdeal.whole A) χ H
    letI := groupIdealAdditiveRigid χ H
    θ.app (Mᘁ) = (θ.app M)ᘁ :=
  fullIdeal_twist_rightDual (GroupIdeal.whole A) χ H (GroupIdeal.whole_surjective A) ha θ M

end TYSemigroups.Diagram.ErasedWord
