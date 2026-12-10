import TYSemigroups.CategoricalTYNecessity

/-! # Reading the Fourier data in the actual fusion vertices (4E.10)
For a commutative indexing group, every entry of the actual associator in the
constructed basis agrees with the specified TY table. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
open VertexGauge VertexGauge.RawCoefficients
noncomputable section
variable {A C k : Type*} [CommGroup A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category C] [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]
    (v : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
    (L : ∀ a : A, X (some a) ⊗ X none ≅ X none)
    (R : ∀ a : A, X none ⊗ X (some a) ≅ X none)
    (sq : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)

include v R sq in
theorem exists_categorical_fourier_data :
    ∃ (v' : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
      (R' : ∀ a : A, X none ⊗ X (some a) ≅ X none)
      (sq' : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
      (B : TYBicharacter A k) (τ : k),
      (Fintype.card A : k) * τ ^ 2 = 1 ∧
      raw X v' L R' sq' labels = normalized (fun a b => B.pairing a b)
        (fun a b => B.pairing a b) (B.fourier τ) := by
  classical
  obtain ⟨v',R',sq',h⟩ := exists_fourier_vertices (k:=k) X v L R sq labels
  let r := raw (k:=k) X v' L R' sq' labels
  have hp := raw_component (k:=k) X v' L R' sq' labels
  have hn : (normalized r.chi r.d r.T).ComponentPentagon := h.normal ▸ hp
  obtain ⟨B,τ,hτ,hc,hd,hm⟩ := (normalizedSolutions_iff r.chi r.d r.T).mp
    ⟨componentPentagon_iff_normalRows.mp hn, ThreeRedExtraction.associatorMatrix_isUnit _ _ _⟩
  exact ⟨v',R',sq',B,τ,hτ,h.normal.trans (by rw [hd,hc,hm])⟩
end
end TYSemigroups.TYChannels
