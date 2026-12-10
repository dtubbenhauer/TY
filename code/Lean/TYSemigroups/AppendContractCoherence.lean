import TYSemigroups.PositiveMonoidal
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! Contraction of the representative boundary is compatible with plain list
reassociation, including the three positions in which the empty list can occur. -/
namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory CategoryTheory.MonoidalCategory

variable {A M k : Type*} [CommGroup A] [Monoid M] [Fintype A] [Field k] [Fintype M]
    (I : GroupIdeal A M) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "P" => fun u : ErasedWord M => pos D (rep u)

private theorem mu_nil_right (U : ErasedWord M) :
    letI := positiveMonoidal I χ hτ
    (appendContract D U []).hom =
      (ρ_ ((P) U)).hom ≫ eqToHom (congrArg (P) (List.append_nil U).symm) := by
  letI := positiveMonoidal I χ hτ
  cases U with
  | nil =>
    change (λ_ (𝟙_ (Diagram.Object D))).hom = (ρ_ _).hom ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    exact unitors_equal
  | cons x xs => rfl

private theorem mu_cast_left {U X : ErasedWord M} (h : U = X) (V : ErasedWord M) :
    letI := positiveMonoidal I χ hτ
    (eqToHom (congrArg (P) h) ▷ (P) V) ≫ (appendContract D X V).hom =
    (appendContract D U V).hom ≫ eqToHom (congrArg (fun w => (P) (w ++ V)) h) := by
  letI := positiveMonoidal I χ hτ
  subst X
  simp

private theorem mu_cast_right (U : ErasedWord M) {V Y : ErasedWord M} (h : V = Y) :
    letI := positiveMonoidal I χ hτ
    ((P) U ◁ eqToHom (congrArg (P) h)) ≫ (appendContract D U Y).hom =
    (appendContract D U V).hom ≫ eqToHom (congrArg (fun w => (P) (U ++ w)) h) := by
  letI := positiveMonoidal I χ hτ
  subst Y
  simp

omit [Fintype M] in
private theorem nonempty_comparison (x y : ErasedLetter M) (xs ys : ErasedWord M) :
    (appendContract D (x::xs) (y::ys)).hom =
      eqToHom (congrArg (pos D) (show (rep (x::xs)).append (rep (y::ys)) = rep ((x::xs) ++ (y::ys)) by
        simp [Word.append, rep, List.map_append])) := rfl

include hτ in
/-- The two composites of boundary contractions agree after the literal
associativity equality of reduced lists. -/
theorem appendContract_assoc (U V W : ErasedWord M) :
    tensorQ D (appendContract D U V).hom (𝟙 ((P) W)) ≫
      (appendContract D (U ++ V) W).hom ≫
      (toPositive D).map (eqToHom (congrArg (Object.mk (R := D)) (List.append_assoc U V W))) =
    eqToHom (wordAssocObj D ((P) U) ((P) V) ((P) W)) ≫
      tensorQ D (𝟙 ((P) U)) (appendContract D V W).hom ≫
        (appendContract D U (V ++ W)).hom := by
  letI := positiveMonoidal I χ hτ
  rw [eqToHom_map]
  change ((appendContract D U V).hom ▷ (P) W) ≫ (appendContract D (U ++ V) W).hom ≫ _ =
    (α_ ((P) U) ((P) V) ((P) W)).hom ≫ ((P) U ◁ (appendContract D V W).hom) ≫ _
  cases U with
  | nil =>
    change (λ_ ((P) V)).hom ▷ (P) W ≫ (appendContract D V W).hom ≫ eqToHom rfl =
      (α_ _ _ _).hom ≫ (𝟙_ _ ◁ (appendContract D V W).hom) ≫ (λ_ _).hom
    rw [leftUnitor_naturality, leftUnitor_tensor]
    simp
    rfl
  | cons x xs =>
    cases V with
    | nil =>
      rw [mu_nil_right I χ hτ, comp_whiskerRight, Category.assoc]
      rw [← Category.assoc ((eqToHom _) ▷ _), mu_cast_left I χ hτ (List.append_nil (x :: xs)).symm W, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      change _ = (α_ _ _ _).hom ≫ _ ◁ (λ_ _).hom ≫ _
      rw [← Category.assoc, triangle]
      rfl
    | cons y ys =>
      cases W with
      | nil =>
        rw [mu_nil_right I χ hτ, mu_nil_right I χ hτ, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [mu_cast_right I χ hτ (x :: xs) (List.append_nil (y :: ys)).symm]
        let m := (appendContract D (x :: xs) (y :: ys)).hom
        change m ▷ (𝟙_ (Diagram.Object D)) ≫ (ρ_ _).hom ≫ eqToHom _ ≫ eqToHom _ =
          (α_ ((P) (x::xs)) ((P) (y::ys)) (𝟙_ _)).hom ≫ _ ◁ (ρ_ _).hom ≫ m ≫ eqToHom _
        simp only [eqToHom_trans]
        rw [rightUnitor_naturality_assoc m]
        change (ρ_ (((P) (x :: xs)) ⊗ ((P) (y :: ys)))).hom ≫ m ≫ _ = _
        rw [rightUnitor_tensor, Category.assoc]
      | cons z zs =>
        simp only [List.cons_append, nonempty_comparison, eqToHom_whiskerRight,
          whiskerLeft_eqToHom, eqToHom_trans]
        change eqToHom _ = eqToHom (wordAssocObj D ((P) (x::xs)) ((P) (y::ys)) ((P) (z::zs))) ≫ eqToHom _
        rw [eqToHom_trans]

end TYSemigroups.Diagram.ErasedWord
