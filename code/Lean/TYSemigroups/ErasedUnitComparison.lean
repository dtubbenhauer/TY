import TYSemigroups.ErasedUnitLaws
import TYSemigroups.WordTensorCoherence
import TYSemigroups.ErasedMonoidal
import TYSemigroups.TargetMonoidal

/-! The actual global unit and tensor comparison make the evaluation on
words a strong monoidal functor. Reduced words include the empty list. -/

namespace TYSemigroups.Diagram

open CategoryTheory
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "B" => fixedBlockFunctor I χ τ hτ

private theorem natural_left {U V : Object D} (f : U ⟶ V) (X : Object D) :
    familyTensorMap I ((B).map f) (𝟙 ((B).obj X)) ≫ (fixedTensorIso I χ hτ V X).hom =
      (fixedTensorIso I χ hτ U X).hom ≫
        (B).map (X := ⟨U.word.append X.word⟩) (Y := ⟨V.word.append X.word⟩) (tensorQ D f (𝟙 X)) := by
  have e := (fixedTensorIso_natural I χ hτ f (𝟙 X)).symm
  rw [(B).map_id] at e
  exact e

private theorem natural_right {U V : Object D} (X : Object D) (f : U ⟶ V) :
    familyTensorMap I (𝟙 ((B).obj X)) ((B).map f) ≫ (fixedTensorIso I χ hτ X V).hom =
      (fixedTensorIso I χ hτ X U).hom ≫
        (B).map (X := ⟨X.word.append U.word⟩) (Y := ⟨X.word.append V.word⟩) (tensorQ D (𝟙 X) f) := by
  have e := (fixedTensorIso_natural I χ hτ (𝟙 X) f).symm
  rw [(B).map_id] at e
  exact e

set_option maxHeartbeats 1000000 in
/-- Package the tensor and unit isomorphisms together with their proven
coherence. In positive words the unit is represented by the global strand. -/
noncomputable def fixedBlockCoreMonoidal :
    letI := ErasedWord.positiveMonoidal I χ hτ
    letI := familyMonoidalCategory I χ hτ
    (B).CoreMonoidal := by
  letI := ErasedWord.positiveMonoidal I χ hτ
  letI := familyMonoidalCategory I χ hτ
  exact {
    εIso := fixedUnitIso I χ hτ
    μIso := fixedTensorIso I χ hτ
    μIso_hom_natural_left := natural_left I χ hτ
    μIso_hom_natural_right := natural_right I χ hτ
    associativity := fixedTensorIso_assoc I χ hτ
    left_unitality := fun X => (fixedUnitIso_left I χ hτ X).symm
    right_unitality := fun X => (fixedUnitIso_right I χ hτ X).symm }

namespace ErasedWord

/-- The actual empty word is sent to the global-unit family. -/
noncomputable def emptyUnitIso :
    familyUnit.{u,0} S k ≅ (toPositive D ⋙ B).obj ⟨([] : ErasedWord S)⟩ := fixedUnitIso I χ hτ

/-- Strong monoidal evaluation of the unit-erased word presentation, using
its existing tensor of diagrams and the §5A associator. -/
noncomputable def evaluationMonoidal :
    letI := monoidal I χ hτ
    letI := familyMonoidalCategory I χ hτ
    (toPositive D ⋙ B).Monoidal := by
  letI := monoidal I χ hτ
  letI := positiveMonoidal I χ hτ
  letI := familyMonoidalCategory I χ hτ
  letI := (representativeCoreMonoidal I χ hτ).toMonoidal
  letI := (fixedBlockCoreMonoidal I χ hτ).toMonoidal
  infer_instance


/-- The strong tensorator on reduced words first grafts the child trees
and then evaluates the prescribed boundary contraction. -/
theorem evaluationMonoidal_μ (U V : Object D) :
    letI := monoidal I χ hτ
    letI := familyMonoidalCategory I χ hτ
    letI := evaluationMonoidal I χ hτ
    Functor.LaxMonoidal.μ (toPositive D ⋙ B) U V =
      (reducedWordComparison I χ hτ U.word V.word).hom := by
  rfl

/-- Its unit comparison sends the unique copy of the global grade to the
identity tree of the empty representative. -/
theorem evaluationMonoidal_ε :
    letI := monoidal I χ hτ
    letI := familyMonoidalCategory I χ hτ
    letI := evaluationMonoidal I χ hτ
    Functor.LaxMonoidal.ε (toPositive D ⋙ B) = (emptyUnitIso I χ hτ).hom := by
  change (emptyUnitIso I χ hτ).hom ≫ (B).map (𝟙 _) = _
  rw [(B).map_id]
  exact Category.comp_id (emptyUnitIso I χ hτ).hom

end ErasedWord
end TYSemigroups.Diagram
