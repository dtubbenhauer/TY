import TYSemigroups.AmbientSimpleLabels
import TYSemigroups.AmbientRigidityCriterion
import TYSemigroups.ErasedEvaluation

/-! Proposition 5D.7 for the actual reduced boundaries, including the empty word. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.ErasedWord

private theorem simple_reflect {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.IsEquivalence]
    {X : C} (h : Simple (F.obj X)) : Simple X where
  mono_isIso_iff_nonzero f _ := by
    rw [← isIso_iff_of_reflects_iso f F, h.mono_isIso_iff_nonzero]
    exact not_congr (by rw [← F.map_zero]; exact F.map_injective.eq_iff)

private theorem simple_equiv_iff {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (E : C ≌ D) (X : C) :
    Simple X ↔ Simple (E.functor.obj X) := by
  refine ⟨fun hx => ?_, simple_reflect E.functor⟩
  apply simple_reflect E.inverse
  exact (Simple.iff_of_iso (E.unitIso.app X)).mp hx

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k)*τ^2=1)
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
local notation "F" => sumToPositive (I := I) (χ := χ) (τ := τ)
local notation "B" => simpleSum I χ (τ := τ)
local notation "B₊" => AmbientSimples.strand I χ (τ := τ)

private noncomputable def representedStrand (t : Option S) : (F).obj (B t) ≅ B₊ t :=
  (Mat_.embedding (Diagram.Object D)).mapIso (eqToIso (congrArg (Diagram.Object.mk (R := D)) (rep_strand t)))

include H in
/-- Decompose any reduced diagram sum into a finite biproduct of its actual labelled strands. -/
theorem exists_simple_biproduct (M : C) :
    ∃ (n : ℕ) (r : Fin n → Option S), Nonempty (M ≅ ⨁ fun i => B (r i)) := by
  letI : (F).Additive := ⟨by intros; rfl⟩
  obtain ⟨n,r,⟨e⟩⟩ := AmbientSimples.exists_strand_biproduct I χ H ((F).obj M)
  refine ⟨n,r,⟨(F).preimageIso (e ≪≫ ?_)⟩⟩
  exact biproduct.mapIso (fun i => (representedStrand I χ (τ := τ) (r i)).symm) ≪≫
    ((F).mapBiproduct (fun i => B (r i))).symm

include H in
/-- Every simple finite sum of reduced words is isomorphic to one unique label. -/
theorem simple_iff_unique_strand (M : C) : Simple M ↔ ∃! t, Nonempty (M ≅ B t) := by
  rw [simple_equiv_iff (F).asEquivalence M, AmbientSimples.simple_iff_unique_strand I χ H]
  apply existsUnique_congr
  intro t
  exact ⟨fun ⟨e⟩ => ⟨(F).preimageIso (e ≪≫ (representedStrand I χ t).symm)⟩,
    fun ⟨e⟩ => ⟨(F).mapIso e ≪≫ representedStrand I χ t⟩⟩
end TYSemigroups.Diagram.ErasedWord
