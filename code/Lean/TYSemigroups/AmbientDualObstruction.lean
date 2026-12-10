import TYSemigroups.MixedEmptyBoundary
import TYSemigroups.ErasedMonoidalExample
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The necessity statements of Proposition 7A.1. A putative dual may be an
arbitrary matrix object, including a sum of mixed words. -/

open CategoryTheory
open scoped MonoidalCategory

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
local notation "J" => Mat_.embedding (Object D)

omit [Fintype A] [Fintype S] in
theorem isUnit_of_full_ideal (h : Function.Surjective I.incl) (s : S) : IsUnit s := by
  obtain ⟨u, hu⟩ := h 1
  have he : I.incl 1 = 1 := by simpa [GroupIdeal.localUnit, hu] using I.localUnit_mul_incl u
  obtain ⟨a, rfl⟩ := h s
  exact ⟨⟨I.incl a, I.incl a⁻¹, by rw [← I.incl.map_mul, mul_inv_cancel, he],
    by rw [← I.incl.map_mul, inv_mul_cancel, he]⟩, rfl⟩

private theorem units_of_product_one {a b : S} (h : a * b = 1) : IsUnit a ∧ IsUnit b := by
  constructor
  · apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    apply Function.Surjective.bijective_of_finite
    exact fun y => ⟨b * y, by simp [← mul_assoc, h]⟩
  · apply IsUnit.isUnit_iff_mulRight_bijective.mpr
    apply Function.Surjective.bijective_of_finite
    exact fun y => ⟨y * a, by simp [mul_assoc, h]⟩

omit [Fintype S] in
private theorem blackProduct_append (U V : ErasedWord S) :
    blackProduct (U ++ V) = Word.mulBlack (blackProduct U) (blackProduct V) := by
  have fold (xs : List (Option S)) (a b : Option S) :
      xs.foldl Word.mulBlack (Word.mulBlack a b) = Word.mulBlack a (xs.foldl Word.mulBlack b) := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      have h : Word.mulBlack (Word.mulBlack a b) x = Word.mulBlack a (Word.mulBlack b x) := by
        cases a <;> cases b <;> cases x <;> simp [Word.mulBlack, mul_assoc]
      simpa only [List.foldl_cons, h] using ih (Word.mulBlack b x)
  rw [blackProduct, List.map_append, List.foldl_append]
  change _ = Word.mulBlack (blackProduct U) _
  have h : Word.mulBlack (blackProduct U) (some 1) = blackProduct U := by
    cases blackProduct U <;> simp [Word.mulBlack]
  exact (congrArg (fun z => (V.map Subtype.val).foldl Word.mulBlack z) h.symm).trans
    (fold _ _ _)

include hτ in
private theorem hom_subsingleton_of_finrank_zero (U V : ErasedWord S)
    (h : Module.finrank k (Hom D U V) = 0) : Subsingleton (Hom D U V) := by
  classical
  letI := CombFamily.finiteIndex (fixedComb D)
  letI := Module.Finite.of_basis (treeBasis I χ τ hτ U V)
  exact Module.finrank_zero_iff.mp h

include hτ in
private theorem empty_vanish (hI : ¬ Function.Surjective I.incl)
    (W : ErasedWord S) (hprod : blackProduct W ≠ some 1) :
    Subsingleton (Hom D [] W) ∧ Subsingleton (Hom D W []) := by
  have hd : Module.finrank k (Hom D [] W) = 0 ∧ Module.finrank k (Hom D W []) = 0 := by
    by_cases hr : 0 < redCount W
    · exact finrank_empty_mixed_of_proper I χ τ hτ hI W hr
    · have hz : redCount W = 0 := Nat.eq_zero_of_not_pos hr
      simp [mixedWord_finrank I χ τ hτ, mixedHomDimension, hz, hprod, Ne.symm hprod]
  exact ⟨hom_subsingleton_of_finrank_zero I χ hτ _ _ hd.1,
    hom_subsingleton_of_finrank_zero I χ hτ _ _ hd.2⟩

/-- The simple labels excluded from ambient duality by the unit support. -/
def excludedLabel (t : Option S) : Prop :=
  match t with
  | none => ¬ Function.Surjective I.incl
  | some s => ¬ IsUnit s

omit [Fintype A] in
private theorem excluded_product (t : Option S) (ht : excludedLabel I t) (W : ErasedWord S) :
    ¬ Function.Surjective I.incl ∧
    blackProduct (strand t ++ W) ≠ some 1 ∧ blackProduct (W ++ strand t) ≠ some 1 := by
  have hsingle : blackProduct (strand t) = t := by
    rw [← rep_blackProduct, rep_strand, Word.blackProduct_one]
  rw [blackProduct_append, blackProduct_append, hsingle]
  cases t with
  | none =>
    refine ⟨ht, ?_, ?_⟩ <;> cases blackProduct W <;> simp [Word.mulBlack]
  | some s =>
    have hs : ¬ IsUnit s := ht
    refine ⟨fun h => hs (isUnit_of_full_ideal I h s), ?_, ?_⟩ <;>
      cases blackProduct W with
      | none => simp [Word.mulBlack]
      | some b =>
        simp only [Word.mulBlack, Option.map₂_some_some, ne_eq, Option.some.injEq]
        intro h
        first | exact hs (units_of_product_one h).1 | exact hs (units_of_product_one h).2

/-- Both coevaluation and evaluation spaces vanish, in either tensor order,
for every finite additive object proposed as a dual. -/
theorem excludedLabel_vanishing (t : Option S) (ht : excludedLabel I t) (Y : C) :
    letI := additiveMonoidalCategory I χ hτ
    let X := (J).obj ⟨strand t⟩
    Subsingleton ((𝟙_ C) ⟶ X ⊗ Y) ∧ Subsingleton (X ⊗ Y ⟶ 𝟙_ C) ∧
      Subsingleton ((𝟙_ C) ⟶ Y ⊗ X) ∧ Subsingleton (Y ⊗ X ⟶ 𝟙_ C) := by
  letI := additiveMonoidalCategory I χ hτ
  have h (W : ErasedWord S) := excluded_product I t ht W
  have l (W : ErasedWord S) := empty_vanish I χ hτ (h W).1 _ (h W).2.1
  have r (W : ErasedWord S) := empty_vanish I χ hτ (h W).1 _ (h W).2.2
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩ <;> intro f g <;> apply Mat_.hom_ext <;> intro i j
  · exact (l (Y.X j.2).word).1.elim _ _
  · exact (l (Y.X i.2).word).2.elim _ _
  · exact (r (Y.X j.1).word).1.elim _ _
  · exact (r (Y.X i.1).word).2.elim _ _


include hτ in
private theorem simpleEnd_nontrivial (t : Option S) :
    Nontrivial (End ((J).obj ⟨strand t⟩)) := by
  apply Module.nontrivial_of_finrank_eq_succ (R := k) (n := 0)
  change Module.finrank k ((J).obj ⟨strand t⟩ ⟶ (J).obj ⟨strand t⟩) = 1
  rw [(singletonSumHomEquiv (k := k) (⟨strand t⟩ : Object D) ⟨strand t⟩).finrank_eq]
  change Module.finrank k (Diagram.Hom D (rep (strand t)) (rep (strand t))) = 1
  rw [rep_strand, Diagram.mixedWord_finrank I χ τ hτ]
  cases t <;> simp [mixedHomDimension]

/-- Neither orientation can satisfy the two triangles for any proposed dual. -/
theorem excludedLabel_no_pairing (t : Option S) (ht : excludedLabel I t) (Y : C) :
    letI := additiveMonoidalCategory I χ hτ
    let X := (J).obj ⟨strand t⟩
    IsEmpty (ExactPairing X Y) ∧ IsEmpty (ExactPairing Y X) := by
  letI := additiveMonoidalCategory I χ hτ
  let X := (J).obj ⟨strand t⟩
  letI : Nontrivial (X ⟶ X) := simpleEnd_nontrivial I χ hτ t
  have h := excludedLabel_vanishing I χ hτ t ht Y
  constructor
  · refine ⟨fun p => ?_⟩
    letI : ExactPairing X Y := p
    let e := (Iso.homCongr (λ_ X).symm (Iso.refl X)).trans
      (tensorRightHomEquiv (𝟙_ C) X Y X)
    exact not_subsingleton (α := X ⟶ X) (e.subsingleton_congr.mpr h.1)
  · refine ⟨fun p => ?_⟩
    letI : ExactPairing Y X := p
    let e := (Iso.homCongr (ρ_ X).symm (Iso.refl X)).trans
      (tensorLeftHomEquiv (𝟙_ C) Y X X)
    exact not_subsingleton (α := X ⟶ X) (e.subsingleton_congr.mpr h.2.2.1)

private theorem not_excluded_of_dual (t : Option S) :
    letI := additiveMonoidalCategory I χ hτ
    let X := (J).obj ⟨strand t⟩
    Nonempty (HasRightDual X) ∨ Nonempty (HasLeftDual X) → ¬ excludedLabel I t := by
  letI := additiveMonoidalCategory I χ hτ
  dsimp only
  intro h ht
  rcases h with hr | hl
  · obtain ⟨p⟩ := hr
    exact (excludedLabel_no_pairing I χ hτ t ht p.rightDual).1.false p.exact
  · obtain ⟨p⟩ := hl
    exact (excludedLabel_no_pairing I χ hτ t ht p.leftDual).2.false p.exact

/-- A black simple admitting either dual is an ambient unit. -/
theorem black_dual_requires_unit (s : S) :
    letI := additiveMonoidalCategory I χ hτ
    let X := (J).obj ⟨strand (some s)⟩
    Nonempty (HasRightDual X) ∨ Nonempty (HasLeftDual X) → IsUnit s := by
  dsimp only
  intro h
  exact Classical.byContradiction (not_excluded_of_dual I χ hτ (some s) h)

/-- A red simple admitting either dual forces the ideal to fill the monoid. -/
theorem red_dual_requires_full_ideal :
    letI := additiveMonoidalCategory I χ hτ
    let X := (J).obj ⟨strand none⟩
    Nonempty (HasRightDual X) ∨ Nonempty (HasLeftDual X) → Function.Surjective I.incl := by
  dsimp only
  intro h
  exact Classical.byContradiction (not_excluded_of_dual I χ hτ none h)

end TYSemigroups.Diagram.ErasedWord
