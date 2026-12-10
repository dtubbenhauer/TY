import TYSemigroups.UnitNaturality
import TYSemigroups.PositiveSemigroupal
import Mathlib.CategoryTheory.Monoidal.Category

/-! # The global unit in the nonempty-representative presentation

A global-unit strand is a unit object: its left and right unitors are the
trivalent contractions at the endpoints. The triangle fuses away a single
interior unit at either of its two adjacent strands.
-/

namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory
variable {A M k : Type*} [CommGroup A] [Monoid M] [Fintype A] [Field k]
    (I : GroupIdeal A M) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ

private theorem castSource {U V W : Word M} (h : U = V) (f : Diagram.Hom D U W) :
    castQ h rfl f = eqToHom (congrArg (pos D) h.symm) ≫ f := by
  cases h; change f = 𝟙 (pos D U) ≫ f; simp

private noncomputable def positiveStruct : MonoidalCategoryStruct (Diagram.Object D) where
  tensorObj := wordTensor D
  whiskerLeft X _ _ g := tensorQ D (𝟙 X) g
  whiskerRight f Y := tensorQ D f (𝟙 Y)
  tensorHom f g := tensorQ D f g
  tensorUnit := pos D (.one (some 1))
  associator := (wordSemigroupal D).assocIso
  leftUnitor X := leftContract D X.word
  rightUnitor X := rightContract D X.word

variable [Fintype M] (hτ : (Fintype.card A : k) * τ^2 = 1)
include hτ in
/-- The monoidal structure before taking strictly reduced words. -/
noncomputable def positiveMonoidal : MonoidalCategory (Diagram.Object D) := by
  letI := positiveStruct I χ (τ := τ)
  exact MonoidalCategory.ofTensorHom
    ((wordSemigroupal D).tensor_id)
    (by intros; rfl) (by intros; rfl)
    (fun f g h j => (wordSemigroupal D).tensor_comp f g h j)
    (fun f g h => (wordSemigroupal D).assoc_natural f g h)
    (fun f => leftContract_natural I χ hτ f)
    (fun f => rightContract_natural I χ hτ f)
    ((wordSemigroupal D).pentagon)
    (fun X Y => by
      have hh := contract_triangle I χ hτ X.word Y.word
      rw [castSource] at hh
      change eqToHom (wordAssocObj D X (pos D (.one (some 1))) Y) ≫ _ = _
      refine (congrArg (fun f => eqToHom (wordAssocObj D X (pos D (.one (some 1))) Y) ≫ f) hh.symm).trans ?_
      simp [wordAssocObj]
      rfl)

end TYSemigroups.Diagram.ErasedWord
