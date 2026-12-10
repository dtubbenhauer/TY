import TYSemigroups.ErasedMixedDimension
import TYSemigroups.ErasedMonoidalExample
import TYSemigroups.ThreeRedTrees

/-! Checks of the closed dimension formula of Proposition 5E.3. -/
namespace TYSemigroups.Diagram

section RedTriple

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

include hτ in
/-- A single red input and three red outputs give one basis element per ideal label. -/
theorem finrank_red_threeRed :
    Module.finrank k (Hom (globalRelations I χ τ) ThreeRedTrees.red ThreeRedTrees.triple) =
      Fintype.card A := by
  classical
  rw [mixedWord_finrank I χ τ hτ]
  change mixedHomDimension I 1 3 none none = Fintype.card A
  norm_num [mixedHomDimension]

end RedTriple

namespace ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

include hτ in
/-- The same red-triple check in the reduced monoid presentation. -/
theorem finrank_red_threeRed :
    let m : ErasedLetter S := ⟨none, by simp⟩
    Module.finrank k (Hom (globalRelations I χ τ) [m] [m,m,m]) = Fintype.card A := by
  classical
  dsimp only
  rw [mixedWord_finrank I χ τ hτ]
  change mixedHomDimension I 1 3 none none = Fintype.card A
  norm_num [mixedHomDimension]

end ErasedWord

namespace Example5E4

open scoped AdjoinedUnit
variable (k : Type*) [Field k] (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations groupIdeal χ τ

include hτ in
/-- Example 5E.4 deduced directly from the mixed-word formula for both actual
sources. Only the local-unit strand has its black product in the ideal. -/
theorem dimensions_from_mixedWord :
    Module.finrank k (ErasedWord.Hom D ([] : ErasedWord S) mm) = 0 ∧
      Module.finrank k (ErasedWord.Hom D localStrand mm) = 1 := by
  classical
  rw [ErasedWord.mixedWord_finrank groupIdeal χ τ hτ, ErasedWord.mixedWord_finrank groupIdeal χ τ hτ]
  change mixedHomDimension groupIdeal 0 2 (some 1) none = 0 ∧
    mixedHomDimension groupIdeal 0 2 (some e) none = 1
  have h₁ : ∀ a : A, groupIdeal.incl a ≠ 1 := fun _ => WithOne.coe_ne_one
  have he : ∃ a : A, groupIdeal.incl a = e := ⟨1, rfl⟩
  simp [mixedHomDimension, h₁, he]

open CategoryTheory
open scoped MonoidalCategory

/-- The same instance of Proposition 5E.3 after embedding words as singleton
sums, with the actual tensor unit and the categorical tensor square of red. -/
theorem monoidal_dimensions_from_mixedWord :
    letI := ErasedWord.additiveMonoidalCategory groupIdeal χ hτ
    let J := Mat_.embedding (ErasedWord.Object D)
    let m := J.obj ⟨[⟨none, by simp⟩]⟩
    Module.finrank k ((𝟙_ (Mat_ (ErasedWord.Object D))) ⟶ m ⊗ m) = 0 ∧
      Module.finrank k (J.obj ⟨localStrand⟩ ⟶ m ⊗ m) = 1 := by
  letI := ErasedWord.additiveMonoidalCategory groupIdeal χ hτ
  let μ := tensorRedIso k χ hτ
  obtain ⟨hEmpty, hLocal⟩ := dimensions_from_mixedWord k χ τ hτ
  constructor
  · exact (Linear.homCongr k (Iso.refl _) μ).finrank_eq.trans
      ((singletonSumHomEquiv (k := k) (⟨[]⟩ : ErasedWord.Object D) ⟨mm⟩).finrank_eq.trans hEmpty)
  · exact (Linear.homCongr k (Iso.refl _) μ).finrank_eq.trans
      ((singletonSumHomEquiv (k := k) (⟨localStrand⟩ : ErasedWord.Object D) ⟨mm⟩).finrank_eq.trans hLocal)

end Example5E4
end TYSemigroups.Diagram
