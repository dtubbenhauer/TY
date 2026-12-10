import TYSemigroups.HopfCenter
import TYSemigroups.ReducedSimpleLabels

/-! Testing local transparency by the actual simple constituents from §5D. -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace TYSemigroups.Diagram.Hopf
open Braiding ErasedWord
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "B" => simpleSum J χ (τ := τ)
attribute [local instance] Braiding.reducedMonoidal
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)

/-- In the split additive category, the whole transparent subcategory consists
exactly of finite biproducts of transparent simple strands. -/
theorem transparent_iff_biproduct (X : C) :
    (∀ Y : C, monodromy I χ c X Y = 𝟙 _) ↔
      ∃ (n : ℕ) (t : Fin n → Option A), Nonempty (X ≅ ⨁ fun i => B (t i)) ∧
        ∀ i, ∀ Y : C, monodromy I χ c (B (t i)) Y = 𝟙 _ := by
  constructor
  · intro h
    obtain ⟨n,t,⟨e⟩⟩ := exists_simple_biproduct J χ H X
    exact ⟨n,t,⟨e⟩,(transparent_biproduct_iff I χ c _).mp ((transparent_iso_iff I χ c e).mp h)⟩
  · rintro ⟨n,t,⟨e⟩,h⟩
    exact (transparent_iso_iff I χ c e).mpr ((transparent_biproduct_iff I χ c _).mpr h)
end TYSemigroups.Diagram.Hopf
