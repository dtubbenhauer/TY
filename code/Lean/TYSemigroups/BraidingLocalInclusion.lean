import TYSemigroups.BraidingRestrictionSums
import TYSemigroups.MonoidalBraidings

/-! Restriction to the monoidal local category, including its empty word.
The inclusion takes its unit to the local identity strand in the ambient
category and uses the previously constructed contraction at that strand. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "C₀" => Mat_ (ErasedWord.Object D₀)
local notation "T" => ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)
local notation "G" => Functor.mapMat_ (IdealRelabelling.functor (IdealRelabelling.includeIdeal I) χ τ H)
local notation "κ" => ErasedWord.sumAppendContract J χ τ
attribute [local instance] reducedMonoidal

private noncomputable def representativeEquiv :
    (Semigroupal.ofMonoidal C₀).Equivalence (additiveSemigroupal D₀) where
  underlying := (T).asEquivalence
  comparison := {
    μ := κ
    natural := ErasedWord.sumAppendContract_natural J χ τ
    assoc := fun U V W => by
      change sumTensorMap D₀ _ _ ≫ _ ≫ (T).map (α_ U V W).hom = _
      rw [ErasedWord.monoidal_associator_eq J χ H]
      exact ErasedWord.sumAppendContract_assoc J χ H U V W }

noncomputable def localRestrictionEquiv (hc : ∀ s t : S, s*t=t*s) :
    (additiveSemigroupal D).Braiding ≃ BraidedCategory C₀ :=
  (restrictionEquiv I χ H hc).trans <|
    (representativeEquiv χ (τ := τ)).braidingEquiv.trans Semigroupal.braidingMonoidalEquiv

/-- The fully faithful inclusion intertwines every local braided crossing
with the ambient one. This includes tensors involving the local empty word,
even if the ambient semigroup has no tensor unit. -/
theorem local_restriction_inclusion (hc : ∀ s t : S, s*t=t*s)
    (c : (additiveSemigroupal D).Braiding) (U V : C₀) :
    (IdealRelabelling.sumInclusionTensor I χ H U V).hom ≫
      (IdealRelabelling.sumInclusion I χ H).map (((localRestrictionEquiv I χ hc c).braiding U V).hom) =
    (c.app ((IdealRelabelling.sumInclusion I χ H).obj U) ((IdealRelabelling.sumInclusion I χ H).obj V)).hom ≫
      (IdealRelabelling.sumInclusionTensor I χ H V U).hom := by
  let b := restrictionEquiv I χ H hc c
  have h := (representativeEquiv χ (τ := τ)).pull_app b.toCrossing U V
  change (κ U V).hom ≫ (T).map (((localRestrictionEquiv I χ hc c).braiding U V).hom) =
    (b.app ((T).obj U) ((T).obj V)).hom ≫ (κ V U).hom at h
  change (_ ≫ (G).map (κ U V).hom) ≫ (G).map ((T).map _) = _ ≫ _ ≫ (G).map (κ V U).hom
  rw [Category.assoc, ← (G).map_comp, h, (G).map_comp, ← Category.assoc,
    restriction_natural_inclusion I χ H hc c, Category.assoc]
  rfl

end TYSemigroups.Diagram.Braiding
