import TYSemigroups.ErasedMonoidalEquivalence
import TYSemigroups.Example5E4

/-! Example 5E.4 inside the additive monoidal category of Theorem 5D.3. -/

open CategoryTheory
open scoped MonoidalCategory

namespace TYSemigroups.Diagram

/-- A map between two singleton sums is determined linearly by its unique entry. -/
def singletonSumHomEquiv {k C : Type*} [CommSemiring k] [Category C] [Preadditive C]
    [CategoryTheory.Linear k C] (X Y : C) :
    ((Mat_.embedding C).obj X ⟶ (Mat_.embedding C).obj Y) ≃ₗ[k] (X ⟶ Y) where
  toFun f := f PUnit.unit PUnit.unit
  invFun f := (Mat_.embedding C).map f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Example5E4

open scoped AdjoinedUnit
variable (k : Type*) [Field k] (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations groupIdeal χ τ
local notation "𝒞" => Mat_ (ErasedWord.Object D)
local notation "J" => Mat_.embedding (ErasedWord.Object D)

/-- Example 5E.4 with the actual monoidal unit as one source and the
nonidentity idempotent strand as the other, for every normalized choice of data. -/
theorem monoidal_hom_dimensions :
    letI := ErasedWord.additiveMonoidalCategory groupIdeal χ hτ
    Module.finrank k ((𝟙_ 𝒞) ⟶ (J).obj ⟨mm⟩) = 0 ∧
      Module.finrank k ((J).obj ⟨localStrand⟩ ⟶ (J).obj ⟨mm⟩) = 1 := by
  change Module.finrank k ((J).obj ⟨[]⟩ ⟶ _) = 0 ∧ _
  constructor
  · exact (singletonSumHomEquiv (k := k)
      (⟨[]⟩ : ErasedWord.Object D) ⟨mm⟩).finrank_eq.trans (empty_to_mm_of_normalized k χ hτ)
  · exact (singletonSumHomEquiv (k := k)
      (⟨localStrand⟩ : ErasedWord.Object D) ⟨mm⟩).finrank_eq.trans (local_to_mm_of_normalized k χ hτ)

/-- The tensor of two single-red summands represents exactly the reduced
two-red word. Its external copy index is the product of two singletons. -/
noncomputable def tensorRedIso :
    letI := ErasedWord.additiveMonoidalCategory groupIdeal χ hτ
    let m := (J).obj ⟨[⟨none, by simp⟩]⟩
    m ⊗ m ≅ (J).obj ⟨mm⟩ :=
  permuteIso (Equiv.punitProd PUnit) (fun _ => Iso.refl _)

/-- Both dimensions with the canonical tensor product of the red simple
object in the codomain. -/
theorem monoidal_tensor_dimensions :
    letI := ErasedWord.additiveMonoidalCategory groupIdeal χ hτ
    let m := (J).obj ⟨[⟨none, by simp⟩]⟩
    Module.finrank k ((𝟙_ 𝒞) ⟶ m ⊗ m) = 0 ∧
      Module.finrank k ((J).obj ⟨localStrand⟩ ⟶ m ⊗ m) = 1 := by
  letI := ErasedWord.additiveMonoidalCategory groupIdeal χ hτ
  let μ := tensorRedIso k χ hτ
  obtain ⟨he, hl⟩ := monoidal_hom_dimensions k χ hτ
  exact ⟨(Linear.homCongr k (Iso.refl _) μ).finrank_eq.trans he,
    (Linear.homCongr k (Iso.refl _) μ).finrank_eq.trans hl⟩

end Example5E4
end TYSemigroups.Diagram
