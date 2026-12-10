import TYSemigroups.WordCoherence
import TYSemigroups.FamilyAssociator
import TYSemigroups.AdditiveAssociator

/-! Categorical form of the associativity axiom for the word tensorator. -/

open CategoryTheory

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "B" => fixedBlockFunctor I χ τ hτ
local notation "μ" => fixedTensorIso I χ hτ
attribute [local instance] CombFamily.finiteIndex

private theorem map_wordCast {U V : Word S} (h : U = V) (t : Option S) (v : (fixedComb D).Index U t →₀ k) :
    (B).map (eqToHom (congrArg (Object.mk (R := D)) h)) t
      (Finsupp.linearEquivFunOnFinite k k _ v) =
    Finsupp.linearEquivFunOnFinite k k _ (castCopies I χ h t v) := by
  cases h
  simp [castCopies]
  rfl

/-- The two word tensorators and the explicit §5A target associator obey
the strong semigroupal functor associativity axiom. -/
theorem fixedTensorIso_assoc (U V W : Object D) :
    familyTensorMap I (μ U V).hom (𝟙 ((B).obj W)) ≫
      (μ ⟨U.word.append V.word⟩ W).hom ≫ (B).map (eqToHom (wordAssocObj D U V W)) =
    (familyAssociator I χ hτ ((B).obj U) ((B).obj V) ((B).obj W)).hom ≫
      familyTensorMap I (𝟙 ((B).obj U)) (μ V W).hom ≫
      (μ U ⟨V.word.append W.word⟩).hom := by
  funext t
  apply LinearMap.ext
  intro x
  let input := (Finsupp.linearEquivFunOnFinite k k _).symm x
  let left :=
    tensorCopiesMap I (tensorPiComparison I χ hτ U.word V.word)
      (fun r => (LinearMap.id : (((fixedComb D).Index W.word r) → k) →ₗ[k] _)) t input
  let alpha := liftChannelMap I (X := (fixedComb D).Index U.word) (Y := (fixedComb D).Index V.word)
    (Z := (fixedComb D).Index W.word) (fun a b c r => (simpleAssociator I χ hτ a b c r).toLinearMap) t input
  let right (v : FusionCopies I ((fixedComb D).Index U.word)
        (FusionCopies I ((fixedComb D).Index V.word) ((fixedComb D).Index W.word)) t →₀ k) :=
    tensorCopiesMap I (fun r => (LinearMap.id : (((fixedComb D).Index U.word r) → k) →ₗ[k] _))
      (tensorPiComparison I χ hτ V.word W.word) t v
  let read := Finsupp.linearEquivFunOnFinite k k ((fixedComb D).Index (U.word.append (V.word.append W.word)) t)
  change (B).map (eqToHom (wordAssocObj D U V W)) t ((Finsupp.linearEquivFunOnFinite k k _)
      (tensorComparison I χ hτ _ _ t ((Finsupp.linearEquivFunOnFinite k k _).symm
        ((Finsupp.linearEquivFunOnFinite k k _) left)))) =
    read (tensorComparison I χ hτ _ _ t ((Finsupp.linearEquivFunOnFinite k k _).symm
      ((Finsupp.linearEquivFunOnFinite k k _) (right ((Finsupp.linearEquivFunOnFinite k k _).symm
        ((Finsupp.linearEquivFunOnFinite k k _) alpha))))))
  simp only [LinearEquiv.symm_apply_apply]
  refine (map_wordCast I χ hτ (Word.append_assoc U.word V.word W.word) t
    (tensorComparison I χ hτ _ _ t left)).trans ?_
  exact congrArg read (DFunLike.congr_fun (tensorComparison_assoc I χ hτ U.word V.word W.word t) input)

end TYSemigroups.Diagram
