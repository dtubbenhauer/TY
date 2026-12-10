import TYSemigroups.WordUnitComparison

/-! Evaluation of the two unit diagrams on reduced boundaries.  These laws
use the actual empty list, list concatenation, and its canonical casts. -/
namespace TYSemigroups.Diagram.ErasedWord

open CategoryTheory
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "B" => fixedBlockFunctor I χ τ hτ

/-- Tensor comparison on a reduced pair. Contract the representative global
unit after applying the positive-word tensorator. -/
noncomputable def reducedWordComparison (U V : ErasedWord S) :
    familyTensor I ((B).obj (pos D (rep U))) ((B).obj (pos D (rep V))) ≅
      (B).obj (pos D (rep (U ++ V))) :=
  fixedTensorIso I χ hτ _ _ ≪≫ (B).mapIso (appendContract D U V)

theorem reducedWordComparison_left (U : ErasedWord S) :
    familyTensorMap I (fixedUnitIso I χ hτ).hom (𝟙 ((B).obj (pos D (rep U)))) ≫
        (reducedWordComparison I χ hτ [] U).hom =
      (familyLeftUnitor I ((B).obj (pos D (rep U)))).hom :=
  fixedUnitIso_left I χ hτ (pos D (rep U))

omit [Fintype S] in
/-- Removing the empty right operand uses exactly the specified right-end
projection of the positive diagram word. -/
theorem appendContract_nil_hom (U : ErasedWord S) :
    (appendContract D U []).hom ≫ eqToHom
      (congrArg (fun X => pos D (rep X)) (List.append_nil U)) = (rightContract D (rep U)).hom := by
  cases U with
  | nil =>
    simp only [appendContract, eqToHom_refl, Category.comp_id, rep, Word.one, leftContract, rightContract]
    rfl
  | cons a as =>
    let h := congrArg (fun X => pos D (rep X)) (List.append_nil (a :: as))
    change ((rightContract D _).hom ≫ eqToHom h.symm) ≫ eqToHom h = _
    simp

theorem reducedWordComparison_right (U : ErasedWord S) :
    familyTensorMap I (𝟙 ((B).obj (pos D (rep U)))) (fixedUnitIso I χ hτ).hom ≫
        (reducedWordComparison I χ hτ U []).hom ≫
          (B).map (eqToHom (congrArg (fun X => pos D (rep X)) (List.append_nil U))) =
      (familyRightUnitor I ((B).obj (pos D (rep U)))).hom := by
  change _ ≫ ((fixedTensorIso I χ hτ _ _).hom ≫ (B).map (appendContract D U []).hom) ≫
    (B).map _ = _
  rw [Category.assoc, ← Functor.map_comp, appendContract_nil_hom]
  exact fixedUnitIso_right I χ hτ (pos D (rep U))

end TYSemigroups.Diagram.ErasedWord
