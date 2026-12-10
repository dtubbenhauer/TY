import TYSemigroups.BraidingClassification
import TYSemigroups.EmbeddedLocalCoherence
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! The monoid version on sums of reduced words, including the empty word.
The unit-crossing equations follow from the two hexagons. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Semigroupal
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- Forgetting the unit on a strong monoidal equivalence retains its actual
tensor comparison and associator coherence. -/
def forgetUnitEquivalence (E : C ≌ D) [E.functor.Monoidal] :
    (ofMonoidal C).Equivalence (ofMonoidal D) where
  underlying := E
  comparison := {
    μ := Functor.Monoidal.μIso E.functor
    natural := fun f g => (Functor.LaxMonoidal.μ_natural E.functor f g).symm
    assoc := fun X Y Z => by
      simpa only [ofMonoidal, Functor.Monoidal.μIso_hom, tensorHom_id, id_tensorHom] using
        Functor.LaxMonoidal.associativity E.functor X Y Z }

/-- The two semigroupal hexagons give the usual mathlib braiding, with
the same crossing on every pair of objects. -/
def braidingMonoidalEquiv : (ofMonoidal C).Braiding ≃ BraidedCategory C where
  toFun b := {
    braiding := b.app
    braiding_naturality_left := fun f Z => by
      simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using b.natural f (𝟙 Z)
    braiding_naturality_right := fun X {_ _} f => by
      simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using b.natural (𝟙 X) f
    hexagon_forward := fun X Y Z => by
      simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using b.hexagon X Y Z
    hexagon_reverse := fun X Y Z => by
      simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using
        (b.toCrossing.reverse_hexagon_iff.mp b.reverse_hexagon) X Y Z }
  invFun b := {
    app := b.braiding
    natural := fun f g => by
      letI := b
      exact BraidedCategory.braiding_naturality f g
    hexagon := fun X Y Z => by
      simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using b.hexagon_forward X Y Z
    reverse_hexagon := by
      apply (Crossing.reverse_hexagon_iff _).mpr
      intro X Y Z
      simpa only [ofMonoidal, tensorHom_id, id_tensorHom] using b.hexagon_reverse X Y Z }
  left_inv _ := rfl
  right_inv _ := rfl

end TYSemigroups.Semigroupal
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "H" => hn.out
local notation "C" => Mat_ (ErasedWord.Object (globalRelations I χ τ))
local notation "E" => ErasedWord.evaluationEquivalence I χ τ H
noncomputable local instance reducedMonoidal : MonoidalCategory C := ErasedWord.additiveMonoidalCategory I χ H

noncomputable def reducedFamilyEquiv :
    (Semigroupal.ofMonoidal C).Equivalence (channelSemigroupal I χ H) := by
  letI := familyMonoidalCategory I χ H
  letI := ErasedWord.additiveEvaluationMonoidal I χ H
  exact Semigroupal.forgetUnitEquivalence (E)

/-- Normalized braidings as mathlib braided monoidal structures on finite
sums of reduced diagrams with the actual empty boundary as unit. -/
noncomputable def reducedBraidingEquiv (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) :
    BraidedCategory C ≃ χ.BraidingParameters τ :=
  Semigroupal.braidingMonoidalEquiv.symm.trans <|
    (reducedFamilyEquiv I χ (τ := τ)).braidingEquiv.symm.trans (channelBraidingEquiv I χ H hc ha)

theorem reducedBraiding_nonempty_iff :
    Nonempty (BraidedCategory C) ↔ (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) ∧ Nonempty (χ.BraidingParameters τ) := by
  constructor
  · rintro ⟨c⟩
    let b := (reducedFamilyEquiv I χ (τ := τ)).braidingEquiv.symm (Semigroupal.braidingMonoidalEquiv.symm c)
    exact ⟨commutative_of_crossing I b.toCrossing, channel_exponent_two I χ H b, ⟨channelParameters I χ H b⟩⟩
  · rintro ⟨hc,ha,⟨p⟩⟩
    exact ⟨(reducedBraidingEquiv I χ (τ := τ) hc ha).symm p⟩

/-- The actual global unit crosses by the two boundary unitors, on either
side of every finite sum. This statement also covers a proper group ideal. -/
theorem empty_boundary_crossings (b : BraidedCategory C) (X : C) :
    (b.braiding (ErasedWord.sumUnit (I := I) (χ := χ) (τ := τ)) X).hom = (λ_ X).hom ≫ (ρ_ X).inv ∧
    (b.braiding X (ErasedWord.sumUnit (I := I) (χ := χ) (τ := τ))).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  letI := b
  exact ⟨CategoryTheory.braiding_tensorUnit_left X, CategoryTheory.braiding_tensorUnit_right X⟩

end TYSemigroups.Diagram.Braiding
