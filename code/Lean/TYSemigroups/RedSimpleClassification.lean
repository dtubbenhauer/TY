import TYSemigroups.RedCellSimples
import TYSemigroups.RedSimpleDimensions

/-! The classification in Proposition 6D.4, indexed by the number of red
strands and by the ideal labels in even degree. -/

namespace TYSemigroups.Diagram.RedCells
open CategoryTheory RedPath
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "B" => fun W => End (Object.mk (R := D) W)

include hτ in
/-- The simple modules of the n-strand algebra. The test module may be in
any universe and only its additive group and Bₙ-module structure are required. -/
theorem redPower_simpleClassification (n : ℕ) (hn : 0 < n) :
    let W : Word S := Word.redPower n hn
    (∀ t : Root D W, IsSimpleModule (B W) (Column D W t.1)) ∧
    (∀ s t : Root D W, Nonempty (Column D W s.1 ≃ₗ[B W] Column D W t.1) ↔ s = t) ∧
    (∀ (M : Type*) [AddCommGroup M] [Module (B W) M] [IsSimpleModule (B W) M],
      ∃! t : Root D W, Nonempty (Column D W t.1 ≃ₗ[B W] M)) := by
  exact ⟨column_simple I χ τ hτ _, column_equiv_iff I χ τ hτ _,
    fun M _ _ _ => existsUnique_column I χ τ hτ _ M⟩

include hτ in
/-- In every odd power, including n=1, the red column is the sole simple module. -/
theorem odd_simple_classification (r : ℕ) (M : Type*) [AddCommGroup M]
    [Module (B (oddWord r)) M] [IsSimpleModule (B (oddWord r)) M] :
    Nonempty (Column D (oddWord r) none ≃ₗ[B (oddWord r)] M) := by
  obtain ⟨t, ht, _⟩ := existsUnique_column I χ τ hτ (oddWord r) M
  rw [odd_root_eq D r t] at ht
  exact ht

include hτ in
/-- In degree 2r+2 an arbitrary simple module determines a unique ideal label. -/
theorem even_simple_classification (r : ℕ) (M : Type*) [AddCommGroup M]
    [Module (B (evenWord r)) M] [IsSimpleModule (B (evenWord r)) M] :
    ∃! t : A, Nonempty (Column D (evenWord r) (some (I.incl t)) ≃ₗ[B (evenWord r)] M) := by
  obtain ⟨z,hz,unique⟩ := existsUnique_column I χ τ hτ (evenWord r) M
  obtain ⟨t,rfl⟩ := (evenRootsEquiv D r).surjective z
  exact ⟨t, hz, fun s hs => (evenRootsEquiv D r).injective (unique (evenRootsEquiv D r s) hs)⟩

end TYSemigroups.Diagram.RedCells
