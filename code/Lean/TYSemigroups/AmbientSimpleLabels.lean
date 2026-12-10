import TYSemigroups.AdditiveEvaluation
import TYSemigroups.RedCellColumns
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Real.Sqrt

/-! Proposition 5D.7. Simplicity is the categorical condition on every monomorphism;
the dimension function is a positive real function on the fusion rules. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.AmbientSimples

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)
local notation "J" => Mat_.embedding (Object D)

/-- One geometric strand as an object of the additive diagram category. -/
abbrev strand (t : Option S) : C := (J).obj ⟨.one t⟩

include H

omit [Fintype S] in
private theorem strand_id_ne_zero (t : Option S) : 𝟙 (strand I χ (τ := τ) t) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : End (strand I χ (τ := τ) t) => f PUnit.unit PUnit.unit) h
  change (𝟙 (strand I χ (τ := τ) t)) _ _ = 0 at h'
  rw [Mat_.id_apply_self] at h'
  exact strand_identity_ne_zero I χ τ H t h'

private theorem other_zero {s t : Option S} (hne : s ≠ t)
    (f : strand I χ (τ := τ) s ⟶ strand I χ t) : f = 0 := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  let b := fixedTreeBasis I χ τ H (.one s) (.one t)
  apply b.repr.injective
  ext i
  obtain ⟨r,i,j⟩ := i
  change FusionProjection I (.of s) r at i
  change FusionProjection I (.of t) r at j
  cases i
  cases j
  exact (hne rfl).elim

private theorem scalar (t : Option S) (f : End (strand I χ (τ := τ) t)) :
    ∃ a : k, f = a • 𝟙 _ := by
  let e := RedCells.rootEndEquiv I χ τ H t
  refine ⟨e (f PUnit.unit PUnit.unit), ?_⟩
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  change f PUnit.unit PUnit.unit = e (f _ _) • (𝟙 (strand I χ (τ := τ) t)) PUnit.unit PUnit.unit
  rw [Mat_.id_apply_self]
  exact (e.symm_apply_apply (f _ _)).symm.trans (RedCells.rootEndEquiv_symm_apply I χ τ H t _)

/-- Every diagram sum splits as a finite biproduct of the named strands. -/
theorem exists_strand_biproduct (M : C) :
    ∃ (n : ℕ) (r : Fin n → Option S), Nonempty (M ≅ ⨁ fun i => strand I χ (τ := τ) (r i)) := by
  classical
  let E := additiveEvaluation I χ τ H
  let X := E.obj M
  let B := strandSum I χ τ X
  let e : B ≅ M := E.preimageIso (strandSumIso I χ τ H X)
  exact ⟨_,_,⟨e.symm ≪≫ Mat_.isoBiproductEmbedding B⟩⟩

/-- Every individual label is a simple object, also in the absence of a global unit. -/
theorem simple_strand (t : Option S) : Simple (strand I χ (τ := τ) t) where
  mono_isIso_iff_nonzero {M} f _ := by
    classical
    constructor
    · intro h hf
      exact strand_id_ne_zero I χ H t (by simpa [hf] using (IsIso.inv_hom_id f).symm)
    · intro hf
      obtain ⟨n,r,⟨e⟩⟩ := exists_strand_biproduct I χ H M
      let X := fun i => strand I χ (τ := τ) (r i)
      have existsComp : ∃ i, biproduct.ι X i ≫ e.inv ≫ f ≠ 0 := by
        by_contra! hz
        have h : e.inv ≫ f = 0 := by
          apply biproduct.hom_ext'
          intro i
          simpa only [comp_zero] using hz i
        exact hf (by simpa using congrArg (fun g => e.hom ≫ g) h)
      obtain ⟨i,hi⟩ := existsComp
      have ht : r i = t := by
        by_contra h
        exact hi (other_zero I χ H h _)
      subst t
      obtain ⟨a,ha⟩ := scalar I χ H (r i) (biproduct.ι X i ≫ e.inv ≫ f)
      have hn : a ≠ 0 := fun z => hi (by simpa [z] using ha)
      let sec := a⁻¹ • (biproduct.ι X i ≫ e.inv)
      have hs : sec ≫ f = 𝟙 _ := by
        simp only [sec, Linear.smul_comp, Category.assoc, ha, smul_smul, inv_mul_cancel₀ hn, one_smul]
        rfl
      exact ⟨⟨sec, (cancel_mono f).mp (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]), hs⟩⟩

/-- Proposition 5D.7, including uniqueness of the label up to isomorphism. -/
theorem simple_iff_unique_strand (M : C) :
    Simple M ↔ ∃! t, Nonempty (M ≅ strand I χ (τ := τ) t) := by
  classical
  constructor
  · intro hM
    letI := hM
    obtain ⟨n,r,⟨e⟩⟩ := exists_strand_biproduct I χ H M
    let X := fun i => strand I χ (τ := τ) (r i)
    have hn : Nonempty (Fin n) := by
      by_contra h
      haveI : IsEmpty (Fin n) := not_nonempty_iff.mp h
      have z : 𝟙 (⨁ X) = 0 := by apply biproduct.hom_ext'; intro i; exact isEmptyElim i
      apply id_nonzero M
      calc
        𝟙 M = e.hom ≫ 𝟙 (⨁ X) ≫ e.inv := by rw [Category.id_comp, e.hom_inv_id]
        _ = 0 := by rw [z, zero_comp, comp_zero]
    obtain ⟨i⟩ := hn
    let inc := biproduct.ι X i ≫ e.inv
    have hi : inc ≠ 0 := by
      intro z
      apply strand_id_ne_zero I χ H (r i)
      have h := congrArg (fun f => f ≫ e.hom ≫ biproduct.π X i) z
      simpa [inc] using h
    haveI : IsIso inc := isIso_of_mono_of_nonzero hi
    let s := (asIso inc).symm
    refine ⟨r i,⟨s⟩,?_⟩
    rintro t ⟨f⟩
    apply Classical.byContradiction
    intro h
    let g := f.symm ≪≫ s
    have z := other_zero I χ H h g.hom
    exact strand_id_ne_zero I χ H t (by simpa [z] using g.hom_inv_id.symm)
  · rintro ⟨t,⟨e⟩,_⟩
    letI := simple_strand I χ H t
    exact Simple.of_iso e

end TYSemigroups.Diagram.AmbientSimples
