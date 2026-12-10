import TYSemigroups.AdjoinedUnitMonoidal
import TYSemigroups.ErasedMixedAbsorption
import TYSemigroups.NonunitalObstruction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! The new unit and the positive red powers in the two factors of the
adjoined-unit equivalence of Proposition 3C.9. -/

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
namespace TYSemigroups.AdjoinedUnit
open Diagram
open scoped AdjoinedUnit
universe u v
variable {A : Type u} {k : Type v} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => ideal A
local notation "D" => globalRelations J χ τ
local notation "D₀" => globalRelations (GroupIdeal.whole A) χ τ
local notation "G" => ErasedWord.evaluationEquivalence (GroupIdeal.whole A) χ τ H
private abbrev SupportVec (k : Type v) [Field k] := ChannelFamily.{u} PUnit.{u+1} k
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "L" => Mat_.embedding (ErasedWord.Object D)
local notation "K" => vecPlusTY χ H

private theorem familyIsZero {B : Type*} (X : ChannelFamily.{u} B k)
    (h : ∀ t, IsEmpty (X.index t)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  funext t
  apply LinearMap.ext
  intro z
  funext j
  exact (h t).false j |>.elim

/-- In the old diagram factor the new unit is a zero object. In the Vec
factor its coordinate space has dimension one. -/
theorem vecPlusTY_unit_support :
    letI := vecPlusTYCategory χ H
    Module.finrank k (((𝟙_ (SupportVec.{u} k × C)).1.index PUnit.unit) → k) = 1 ∧ IsZero (𝟙_ (SupportVec.{u} k × C)).2 := by
  classical
  letI := vecPlusTYCategory χ H
  rw [vecPlusTY_unit_obj χ H]
  constructor
  · change Module.finrank k ((ULift.{u} (PLift ((some (1 : WithOne A)) = some 1))) → k) = 1
    rw [Module.finrank_eq_card_basis (Pi.basisFun k _)]
    letI : Unique (PLift ((some (1 : WithOne A)) = some 1)) := ⟨⟨⟨rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp
  · change IsZero ((G).inverse.obj (((split A k).obj (familyUnit.{u,0} (WithOne A) k)).2))
    apply (G).inverse.map_isZero
    apply familyIsZero
    intro t
    refine ⟨fun x => ?_⟩
    have ht : oldLabel A t = some (1 : WithOne A) := x.down.down
    cases t with
    | none => cases ht
    | some a => exact WithOne.coe_ne_one (Option.some.inj ht)

omit [Fintype A] in
private theorem noNewRoot (a : A) : (J).incl a ≠ 1 := WithOne.coe_ne_one

omit [Fintype A] in
private theorem mulBlack_ne_newUnit (x y : Option (WithOne A)) (hx : x ≠ some 1) :
    Word.mulBlack x y ≠ some 1 := by
  rcases x with _ | (_ | a)
  · simp [Word.mulBlack]
  · exact (hx rfl).elim
  · rcases y with _ | (_ | b) <;> intro h <;> cases h

omit [Fintype A] in
private theorem nonemptyBoundary (x : ErasedLetter (WithOne A)) (xs : ErasedWord (WithOne A)) :
    (ErasedWord.rep (x :: xs)).blackProduct ≠ some 1 := by
  change (xs.map Subtype.val).foldl Word.mulBlack x.val ≠ some 1
  suffices step : ∀ (ys : List (Option (WithOne A))) (a : Option (WithOne A)), a ≠ some 1 →
      ys.foldl Word.mulBlack a ≠ some 1 from step _ _ x.property
  intro ys
  induction ys with
  | nil => exact fun _ h => h
  | cons b ys ih => exact fun a ha => ih _ (mulBlack_ne_newUnit a b ha)

open scoped Classical in
private theorem globalRootCount (U : ErasedWord (WithOne A)) :
    mixedRootMultiplicity J (ErasedWord.rep U).redCount (ErasedWord.rep U).blackProduct (some 1) =
      if U = [] then 1 else 0 := by
  classical
  cases U with
  | nil => simp [mixedRootMultiplicity]
  | cons x xs =>
    have hb := nonemptyBoundary x xs
    simp only [mixedRootMultiplicity, hb, ↓reduceIte, Option.some.injEq, noNewRoot,
      not_false_eq_true, exists_false, Option.some_ne_none, List.cons_ne_nil]
    split_ifs <;> rfl

attribute [local instance] CombFamily.finiteIndex

open scoped Classical in
/-- For arbitrary finite sums the new vector-space dimension counts precisely
the empty boundary summands. Every nonempty reduced word belongs to the old sector. -/
theorem vecPlusTY_finrank (M : Mat_ (ErasedWord.Object D)) :
    Module.finrank k ((((K).functor.obj M).1.index PUnit.unit) → k) =
      ∑ j : M.ι, if (M.X j).word = [] then 1 else 0 := by
  classical
  rw [Module.finrank_eq_card_basis (Pi.basisFun k _)]
  let e := additiveEvaluation_sumIso J χ τ H ((ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)).obj M)
  refine (card_index_of_channelIso e (some 1)).trans ?_
  change Fintype.card (Σ j : M.ι, (fixedComb D).Index (ErasedWord.rep (M.X j).word) (some 1)) = _
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (fixedComb_channel_card D _ _).trans (globalRootCount _))

private theorem vecIsZero_iff (X : SupportVec.{u} k) :
    IsZero X ↔ Fintype.card (X.index PUnit.unit) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  constructor
  · intro hz
    refine ⟨fun j => ?_⟩
    have h := congrArg (fun f : X ⟶ X => (f PUnit.unit (fun _ => 1)) j)
      (hz.eq_of_src (𝟙 X) 0)
    exact one_ne_zero (α := k) h
  · intro h
    exact familyIsZero X (fun ⟨⟩ => h)

/-- The entire Vec component vanishes exactly when no summand of the
reduced diagram object is the empty boundary. -/
theorem vecPlusTY_isZero_iff (M : Mat_ (ErasedWord.Object D)) :
    IsZero (((K).functor.obj M).1) ↔ ∀ j : M.ι, (M.X j).word ≠ [] := by
  classical
  rw [vecIsZero_iff, ← Module.finrank_eq_card_basis (Pi.basisFun k _), vecPlusTY_finrank χ H]
  simp [Finset.sum_eq_zero_iff, Finset.filter_eq_empty_iff, Set.eq_empty_iff_forall_not_mem]

/-- Evaluating the actual reduced word `mⁿ` in Vec times the old diagrams
gives one new-unit copy at degree zero, and none at every positive power. -/
theorem vecPlusTY_redPower_finrank (n : ℕ) :
    Module.finrank k ((((K).functor.obj ((L).obj ⟨ErasedWord.redPower (WithOne A) n⟩)).1.index PUnit.unit) → k) =
      if n = 0 then 1 else 0 := by
  classical
  rw [vecPlusTY_finrank χ H]
  change (∑ _ : PUnit, if ErasedWord.redPower (WithOne A) n = [] then 1 else 0) = _
  simp [ErasedWord.redPower]

/-- The Vec component of every positive red power is categorically zero. -/
theorem vecPlusTY_redPower_isZero (n : ℕ) (hn : 0 < n) :
    IsZero (((K).functor.obj ((L).obj ⟨ErasedWord.redPower (WithOne A) n⟩)).1) := by
  apply familyIsZero
  rintro ⟨⟩
  apply Fintype.card_eq_zero_iff.mp
  have h := vecPlusTY_redPower_finrank χ H n
  rwa [Module.finrank_eq_card_basis (Pi.basisFun k _), if_neg (Nat.ne_of_gt hn)] at h

end TYSemigroups.AdjoinedUnit
