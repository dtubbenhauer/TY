import TYSemigroups.BraidingNormalForm
import TYSemigroups.BraidingLocalInclusion
import TYSemigroups.SingletonPivotalChannel
import TYSemigroups.LocalPivotalClassification

/-! Matrix entries for the restriction of actual braided crossings to reduced local strands. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Drinfeld
open Braiding
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Fintype A] [Semigroup S] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "B" => ErasedWord.simpleSum J χ (τ := τ)
local notation "T" => ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)
local notation "κ" => ErasedWord.sumAppendContract J χ τ
local notation "M₀" => Mat_.embedding (Object D₀)
attribute [local instance] Braiding.reducedMonoidal

private noncomputable def repEquiv :
    (Semigroupal.ofMonoidal C).Equivalence (additiveSemigroupal D₀) where
  underlying := (T).asEquivalence
  comparison := {
    μ := κ
    natural := ErasedWord.sumAppendContract_natural J χ τ
    assoc := fun U V W => by
      change sumTensorMap D₀ _ _ ≫ _ ≫ (T).map (α_ U V W).hom = _
      rw [ErasedWord.monoidal_associator_eq J χ hn.out]
      exact ErasedWord.sumAppendContract_assoc J χ hn.out U V W }

private noncomputable def wordEntry (b : (additiveSemigroupal D₀).Braiding) (U V : Word A) :
    ErasedWord.pos D₀ (U.append V) ⟶ ErasedWord.pos D₀ (V.append U) :=
  (b.app ((M₀).obj ⟨U⟩) ((M₀).obj ⟨V⟩)).hom (.unit,.unit) (.unit,.unit)

omit hn in
private theorem entry_cast (b : (additiveSemigroupal D₀).Braiding) {U V X Y : Word A}
    (f : U = X) (g : V = Y) :
    wordEntry χ b U V =
      (ErasedWord.positiveTensorIso D₀ (eqToIso (congrArg (ErasedWord.pos D₀) f))
        (eqToIso (congrArg (ErasedWord.pos D₀) g))).hom ≫ wordEntry χ b X Y ≫
      (ErasedWord.positiveTensorIso D₀ (eqToIso (congrArg (ErasedWord.pos D₀) g))
        (eqToIso (congrArg (ErasedWord.pos D₀) f))).inv := by
  subst X
  subst Y
  have idIso (U V : Word A) :
      ErasedWord.positiveTensorIso D₀ (Iso.refl (ErasedWord.pos D₀ U))
        (Iso.refl (ErasedWord.pos D₀ V)) = Iso.refl (ErasedWord.pos D₀ (U.append V)) := by
    apply Iso.ext
    change tensorQ D₀ (ofRaw D₀ (.id _)) (ofRaw D₀ (.id _)) = ofRaw D₀ (.id _)
    rw [tensorQ_ofRaw]
    exact law_eq D₀ (.tensor_id _ _)
  simp only [eqToIso_refl, idIso, Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp]

/-- Matrix entry of the actual restricted crossing, including the contractions
which insert or erase any occurrences of the local unit. -/
theorem reduced_crossing_entry (c : (additiveSemigroupal D).Braiding) (x y : Option A) :
    let hc := commutative_of_braiding I χ H c
    (((localRestrictionEquiv I χ hc c).braiding (B x) (B y)).hom (.unit,.unit) (.unit,.unit)) =
      ((ErasedWord.pairingBoundary J χ (τ := τ) x y).hom ≫
        (show ErasedWord.pos D₀ _ ⟶ ErasedWord.pos D₀ _ from
          crossingAt J χ (restrictionEquiv I χ H hc c) x y) ≫
        (ErasedWord.pairingBoundary J χ (τ := τ) y x).inv) := by
  let hc := commutative_of_braiding I χ H c
  let b := restrictionEquiv I χ H hc c
  let z := ((localRestrictionEquiv I χ hc c).braiding (B x) (B y)).hom
  let U := ErasedWord.strand x
  let V := ErasedWord.strand y
  have h := (repEquiv χ (τ := τ)).pull_app b.toCrossing (B x) (B y)
  change (κ (B x) (B y)).hom ≫ (T).map z = (b.app _ _).hom ≫ (κ (B y) (B x)).hom at h
  have e := congrArg (fun f => f (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) h
  dsimp only at e
  simp only [Mat_.comp_apply] at e
  change (∑ j : PUnit × PUnit, _) = ∑ j : PUnit × PUnit, _ at e
  rw [Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit),
    Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit)] at e
  simp only [ErasedWord.sumAppendContract, permuteIso, permuteMap, Equiv.refl_apply,
    dif_pos rfl, eqToHom_refl, Category.comp_id] at e
  split_ifs at e <;> try { exfalso; apply_assumption; rfl }
  change (ErasedWord.appendContract D₀ U V).hom ≫ z (.unit,.unit) (.unit,.unit) =
    wordEntry χ b (ErasedWord.rep U) (ErasedWord.rep V) ≫ (ErasedWord.appendContract D₀ V U).hom at e
  rw [entry_cast χ b (ErasedWord.rep_strand x) (ErasedWord.rep_strand y)] at e
  apply (cancel_epi (ErasedWord.appendContract D₀ U V).hom).mp
  refine e.trans ?_
  simp [ErasedWord.pairingBoundary, U, V, wordEntry, crossingAt, Category.assoc, b, hc]

end TYSemigroups.Diagram.Drinfeld
