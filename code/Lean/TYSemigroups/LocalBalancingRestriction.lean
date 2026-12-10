import TYSemigroups.BalancingUnit
import TYSemigroups.BalanceTransport
import TYSemigroups.BraidingLocalInclusion
import TYSemigroups.BraidingNormalForm
import TYSemigroups.RibbonResolution

/-! Restrict an ambient balancing along the fully faithful diagram inclusion
of the local ideal, including its genuine local empty word. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D
local notation "C₀" => Mat_ (ErasedWord.Object D₀)
local notation "G" => IdealRelabelling.sumInclusion I χ H
local notation "μ" => IdealRelabelling.sumInclusionTensor I χ H
attribute [local instance] reducedMonoidal

noncomputable def restrictTwistIso (θ : 𝟭 (DiagramSum D) ≅ 𝟭 _) : 𝟭 C₀ ≅ 𝟭 C₀ :=
  NatIso.ofComponents (fun X => (G).preimageIso (θ.app ((G).obj X)))
    (fun {X Y} f => by
      apply (G).map_injective
      change (G).map (f ≫ (G).preimage (θ.hom.app _)) =
        (G).map ((G).preimage (θ.hom.app _) ≫ f)
      simp only [Functor.map_comp, Functor.map_preimage]
      exact θ.hom.naturality ((G).map f))

theorem restrictTwistIso_app (θ : 𝟭 (DiagramSum D) ≅ 𝟭 _) (X : C₀) :
    (G).map ((restrictTwistIso I χ θ).hom.app X) = θ.hom.app ((G).obj X) := (G).map_preimage _

/-- The restriction satisfies the balancing law for the restricted actual
braiding. Its image under inclusion is the component of the ambient twist. -/
noncomputable def restrictBalance (hc : ∀ s t : S, s*t=t*s) (c : (P).Braiding)
    (θ : Semigroupal.Balance c) :
    Semigroupal.Balance (Semigroupal.braidingMonoidalEquiv.symm (localRestrictionEquiv I χ hc c)) := by
  let T := restrictTwistIso I χ θ.val
  let b := localRestrictionEquiv I χ hc c
  refine ⟨T, ?_⟩
  intro X Y
  change T.hom.app (X ⊗ Y) = (T.hom.app X ⊗ T.hom.app Y) ≫ (b.braiding X Y).hom ≫ (b.braiding Y X).hom
  apply (G).map_injective
  apply (cancel_epi (μ X Y).hom).mp
  have nat : (μ X Y).hom ≫ θ.val.hom.app ((G).obj (X ⊗ Y)) =
      θ.val.hom.app ((P).tensor ((G).obj X) ((G).obj Y)) ≫ (μ X Y).hom :=
    θ.val.hom.naturality (μ X Y).hom
  have ten : (μ X Y).hom ≫ (G).map (T.hom.app X ⊗ T.hom.app Y) =
      (P).tensorMap (θ.val.hom.app ((G).obj X)) (θ.val.hom.app ((G).obj Y)) ≫ (μ X Y).hom := by
    change _ ≫ (G).map (ErasedWord.sumTensorMap D₀ _ _) = _
    rw [IdealRelabelling.sumInclusionTensor_natural]
    simp only [T, restrictTwistIso_app]
    rfl
  rw [show (G).map (T.hom.app (X ⊗ Y)) = _ from restrictTwistIso_app I χ _ _, nat,
    θ.property, Functor.map_comp, Functor.map_comp, ← Category.assoc (μ X Y).hom, ten]
  simp only [Category.assoc]
  rw [← Category.assoc (μ X Y).hom, local_restriction_inclusion I χ hc c X Y]
  simp only [Category.assoc]
  rw [local_restriction_inclusion I χ hc c Y X]

/-- The restriction fixes the local unit. Its ambient representative is
the black identity of the ideal even for a proper ideal. -/
theorem restrictBalance_local_unit (hc : ∀ s t : S, s*t=t*s) (c : (P).Braiding)
    (θ : Semigroupal.Balance c) :
    (restrictBalance I χ hc c θ).val.hom.app
      (ErasedWord.sumUnit (I := J) (χ := χ) (τ := τ)) = 𝟙 _ :=
  balancing_unit (localRestrictionEquiv I χ hc c) _ (restrictBalance I χ hc c θ).property

/-- All of the restricted finite-sum twist components commute with the
chosen §7A right dual, even when the ambient category has no tensor unit. -/
theorem restriction_ribbon (hc : ∀ s t : S, s*t=t*s) (c : (P).Braiding)
    (θ : Semigroupal.Balance c) (X : C₀) :
    letI := ErasedWord.groupIdealAdditiveRigid χ H
    let t := (restrictBalance I χ hc c θ).val.hom
    t.app (Xᘁ) = (t.app X)ᘁ :=
  ErasedWord.local_twist_rightDual χ H (exponent_two_of_braiding I χ H c) _ X

end TYSemigroups.Diagram.Braiding
