import TYSemigroups.ColumnIntertwiner
import TYSemigroups.RedCellColumns
import TYSemigroups.RedCellRoots

/-! Proposition 6D.4 for a positive word. Every simple left module is a column
of actual splitting diagrams. The exhaustion argument uses only the addition
and left endomorphism action on the given module, in arbitrary universe. -/
namespace TYSemigroups.Diagram.RedCells
open CategoryTheory

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "C" => fixedComb D
local notation "B" => (fun W => End (Object.mk (R := D) W))
attribute [local instance] CombFamily.finiteIndex

include hτ in
/-- Any nonzero path column generates the whole root module under postcomposition. -/
theorem column_simple (W : Word S) (t : Root D W) :
    IsSimpleModule (B W) (Column D W t.val) := by
  classical
  let κ := columnCoordinates I χ τ hτ W t.val
  let E := RedBlocks.allBlocks I χ τ hτ W
  letI : Nonempty ((C).Index W t.val) := t.property
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨κ.symm.injective.nontrivial, ?_⟩
  intro v hv w
  obtain ⟨m,hm⟩ := exists_mulVec_eq (κ v) (κ w) (fun h => hv (κ.map_eq_zero_iff.mp h))
  let f := E.symm (Pi.single t.val m)
  refine ⟨f,κ.injective ?_⟩
  change κ (f • v) = κ w
  rw [columnCoordinates_smul]
  change (E (E.symm (Pi.single t.val m)) t.val).mulVec (κ v) = κ w
  rwa [E.apply_symm_apply, Pi.single_eq_same]

include hτ in
/-- Two occurring roots give equivalent postcomposition modules exactly when
they agree. A block identity fixes one column and kills every other root. -/
theorem column_equiv_iff (W : Word S) (t s : Root D W) :
    Nonempty (Column D W t.val ≃ₗ[B W] Column D W s.val) ↔ t = s := by
  classical
  constructor
  · rintro ⟨e⟩
    by_contra h
    have hst : s.val ≠ t.val := fun eq => h (Subtype.ext eq.symm)
    let E := RedBlocks.allBlocks I χ τ hτ W
    let z := E.symm (Pi.single t.val 1)
    letI := column_simple I χ τ hτ W t
    letI := IsSimpleModule.nontrivial (B W) (Column D W t.val)
    obtain ⟨v,hv⟩ := exists_ne (0 : Column D W t.val)
    have h₁ : z • v = v := by
      apply (columnCoordinates I χ τ hτ W t.val).injective
      rw [columnCoordinates_smul]
      simp [z, E]
    have h₀ : z • e v = 0 := by
      apply (columnCoordinates I χ τ hτ W s.val).injective
      rw [columnCoordinates_smul, map_zero]
      simp [z, E, Pi.single_eq_of_ne hst]
    exact hv (e.map_eq_zero_iff.mp (by rw [← h₁, e.map_smul]; exact h₀))
  · rintro rfl
    exact ⟨LinearEquiv.refl _ _⟩

include hτ in
/-- Exhaustion for an arbitrary simple left module. Its unique occurring
root determines an isomorphism to the actual diagram Hom-space. -/
theorem existsUnique_column (W : Word S) (M : Type*) [AddCommGroup M]
    [Module (B W) M] [IsSimpleModule (B W) M] :
    ∃! t : Root D W, Nonempty (Column D W t.val ≃ₗ[B W] M) := by
  obtain ⟨t,ht,⟨f⟩⟩ := exists_simple_column (X := Object.mk (R := D) W)
    (fun t => Object.mk (.one t)) ((C).Index W) (fun _ a => (C).P a) (fun _ a => (C).J a)
    ((C).complete W) (fun t ht => column_simple I χ τ hτ W ⟨t,ht⟩) M
  refine ⟨⟨t,ht⟩, ⟨f⟩, ?_⟩
  rintro s ⟨g⟩
  exact (column_equiv_iff I χ τ hτ W s ⟨t,ht⟩).mp ⟨g.trans f.symm⟩

end TYSemigroups.Diagram.RedCells
