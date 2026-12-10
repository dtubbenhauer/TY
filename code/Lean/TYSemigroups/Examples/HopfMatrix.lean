import TYSemigroups.HopfConstituents
import TYSemigroups.Examples.BraidingOutsideIdeal
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! Example 8E.3: the actual nine local Hopf closures, ordered by
the tensor unit, the nontrivial invertible simple, and the red simple. -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace TYSemigroups.Examples.HopfMatrix
open Diagram Diagram.Braiding Diagram.ErasedWord ComplexOrderTwo
noncomputable section
local notation "J" => GroupIdeal.whole C₂
local notation "I₀" => BraidingOutsideIdeal.ideal
local notation "c" => BraidingOutsideIdeal.braiding
local notation "χ" => bicharacter
local notation "t₀" => sqrtTwo⁻¹
local notation "H" => normalization sqrtTwo_sq
local notation "D₀" => globalRelations J χ t₀
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "B" => simpleSum J χ (τ := t₀)
local instance : Fact ((Fintype.card C₂ : ℂ) * t₀^2 = 1) := ⟨H⟩
attribute [local instance] Braiding.reducedMonoidal
local notation "j" => Equiv.symm (localPivotalEquiv χ H) (Pivotal.plusSign ℂ)

def label : Fin 3 → Option C₂ := ![some 1, some g, none]
def matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,1,sqrtTwo; 1,1,-sqrtTwo; sqrtTwo,-sqrtTwo,0]

/-- These are the nine pivotal closures. The outside labels of the ambient
monoid do not change the local unit where these traces live. -/
theorem entries (a b : Fin 3) :
    Hopf.link I₀ χ c j (B (label a)) (B (label b)) = matrix a b • 𝟙 (𝟙_ C) := by
  have d : Pivotal.redDimension (localPivotalEquiv χ H j) t₀ = sqrtTwo := by
    rw [Equiv.apply_symm_apply]
    simp [Pivotal.redDimension, Pivotal.plusSign]
  have hv : (χ).value g g ≠ 1 := by rw [value_g_g]; norm_num
  have rz : Hopf.link I₀ χ c j (B none) (B none) = 0 := by
    classical
    have hn : ¬ ∀ a : C₂, (χ).value a a = 1 := by intro h; exact hv (h g)
    rw [Hopf.link_red_red_alternating, if_neg hn, zero_smul]
  have bm (x : C₂) := Hopf.link_black_red I₀ χ c j x
  have mb (x : C₂) := Hopf.link_red_black I₀ χ c j x
  simp only [d] at bm mb
  fin_cases a <;> fin_cases b <;>
    change Hopf.link I₀ χ c j (B _) (B _) = _ • 𝟙 _
  · exact (Hopf.link_black_black I₀ χ c j 1 1).trans (one_smul ℂ _).symm
  · exact (Hopf.link_black_black I₀ χ c j 1 g).trans (one_smul ℂ _).symm
  · simpa only [TYBicharacter.value_one_left, mul_one] using bm 1
  · exact (Hopf.link_black_black I₀ χ c j g 1).trans (one_smul ℂ _).symm
  · exact (Hopf.link_black_black I₀ χ c j g g).trans (one_smul ℂ _).symm
  · simpa only [value_g_g, mul_neg_one] using bm g
  · simpa only [TYBicharacter.value_one_left, mul_one] using mb 1
  · simpa only [value_g_g, mul_neg_one] using mb g
  · exact rz.trans (zero_smul ℂ _).symm

theorem determinant : matrix.det = -8 := by
  rw [Matrix.det_fin_three]
  change 1 * 1 * 0 - 1 * (-sqrtTwo) * (-sqrtTwo) - 1 * 1 * 0 +
    1 * (-sqrtTwo) * sqrtTwo + sqrtTwo * 1 * (-sqrtTwo) - sqrtTwo * 1 * sqrtTwo = _
  linear_combination -4 * sqrtTwo_sq

/-- Exactly the unit is transparent among the three simple objects. -/
theorem transparent_simple_iff (t : Option C₂) :
    (∀ Y : C, Hopf.monodromy I₀ χ c (B t) Y = 𝟙 _) ↔ t = some 1 := by
  cases t with
  | none =>
    rw [Hopf.red_transparent_iff]
    constructor
    · rintro ⟨h,_⟩
      have he := h g
      rw [value_g_g] at he
      norm_num at he
    · intro h
      cases h
  | some a =>
    rw [Hopf.black_transparent_iff]
    rcases cases_eq a with rfl | rfl
    · simp [TYBicharacter.value]
    · norm_num [g_ne_one]

/-- Nondegeneracy of the Ising category: the transparent objects are
exactly finite biproducts of copies of its actual tensor unit. -/
theorem transparent_iff_sum_of_units (X : C) :
    (∀ Y : C, Hopf.monodromy I₀ χ c X Y = 𝟙 _) ↔
      ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  have unit : B (some 1) = 𝟙_ C := by simp [simpleSum, strandObject]; rfl
  constructor
  · intro h
    obtain ⟨n,t,⟨e⟩, ht⟩ := (Hopf.transparent_iff_biproduct I₀ χ c X).mp h
    refine ⟨n,⟨e ≪≫ biproduct.mapIso (fun i => eqToIso ?_)⟩⟩
    change B (t i) = 𝟙_ C
    rw [(transparent_simple_iff (t i)).mp (ht i), unit]
  · rintro ⟨n,⟨e⟩⟩
    apply (Hopf.transparent_iso_iff I₀ χ c e).mpr
    apply (Hopf.transparent_biproduct_iff I₀ χ c _).mpr
    intro i
    change ∀ Y : C, Hopf.monodromy I₀ χ c (𝟙_ C) Y = 𝟙 _
    rw [← unit]
    exact (transparent_simple_iff (some 1)).mpr rfl

end
end TYSemigroups.Examples.HopfMatrix
