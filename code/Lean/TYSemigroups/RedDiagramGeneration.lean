import TYSemigroups.RedBlockAlgebra
import TYSemigroups.RedPathAction
import TYSemigroups.RedClockGeneration

/-! The image of each placed diagram generator in the fixed splitting-comb
coordinates, and generation of the full diagram endomorphism algebra. -/
namespace TYSemigroups.Diagram.RedSites

open RedBlocks RedPath RedClock
open scoped Classical
noncomputable section

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

omit [Fintype A] in
/-- A clock at an odd paper site is diagonal, and a shift at an even site
has a single nonzero entry in each column. -/
private theorem operator_entry {J : Type*} {r n : ℕ} (t₀ : J → A)
    (s : J) (i : Fin n) (x : A) (a b : Path A r)
    (hi : i.val % 2 ≠ 0 → i.val/2 < r) :
    operator χ t₀ i x s b a =
    if b = actionTarget a i.val x then actionWeight χ (t₀ s) a i.val x else 0 := by
  classical
  by_cases h : i.val % 2 = 0
  · by_cases eq : b = a
    · subst b
      simp [operator, clock, actionWeight, actionTarget, h]
    · simp [operator, clock, actionWeight, actionTarget, Matrix.diagonal_apply, h, eq]
  · simp [operator, shift, actionWeight, actionTarget, h, hi h]

private theorem generation_of_coordinates {K B₁ B₂ α : Type*} [CommSemiring K]
    [Semiring B₁] [Semiring B₂] [Algebra K B₁] [Algebra K B₂]
    (e : B₁ ≃ₐ[K] B₂) (f : α → B₁) (g : α → B₂) (h : ∀ a, e (f a) = g a)
    (hg : Algebra.adjoin K (Set.range g) = ⊤) : Algebra.adjoin K (Set.range f) = ⊤ := by
  let C := Algebra.adjoin K (Set.range f)
  have le : Algebra.adjoin K (Set.range g) ≤ C.comap e.symm.toAlgHom := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change e.symm (g i) ∈ Algebra.adjoin K (Set.range f)
    rw [← h i, e.symm_apply_apply]
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  rw [hg] at le
  apply top_unique
  intro b _
  have hm := le (show e b ∈ (⊤ : Subalgebra K B₂) from trivial)
  change e.symm (e b) ∈ C at hm
  rwa [e.symm_apply_apply] at hm

/-- Lemma 6B.3 in the odd matrix algebra, evaluated on the actual placed
Fourier diagram at every site. -/
theorem oddEquiv_u (r : ℕ) (i : Fin (2*r+2)) (x : A) :
    oddEquiv I χ τ hτ (r+1) (u D χ (2*r+1) i x) = oddOp χ (r+1) i x := by
  classical
  ext b a
  rw [oddEquiv_action_entry I χ τ hτ _ _ _ _ _ _ (odd_action I χ hτ r i x a)]
  exact (operator_entry χ (fun _ : PUnit.{1} => (1 : A)) PUnit.unit i x a b (by omega)).symm

/-- Lemma 6B.3 simultaneously in all the even root blocks. -/
theorem evenEquiv_u (r : ℕ) (i : Fin (2*r+1)) (x : A) :
    evenEquiv I χ τ hτ r (u D χ (2*r) i x) = evenOp χ r i x := by
  classical
  ext t b a
  rw [evenEquiv_action_entry I χ τ hτ _ _ _ _ _ _ _ (even_action I χ hτ r i x t a)]
  exact (operator_entry χ id t i x a b (by omega)).symm

include hτ in
/-- In every positive red power of length at least two the actual Fourier
diagrams generate the whole presented diagram endomorphism algebra. -/
theorem diagram_generates (d : ℕ) :
    Algebra.adjoin k (Set.range fun ix : Fin (d+1) × A => u D χ d ix.1 ix.2) = ⊤ := by
  by_cases he : d%2 = 0
  · obtain ⟨r,rfl⟩ : ∃ r, d = 2*r := ⟨d/2, by omega⟩
    exact generation_of_coordinates (evenEquiv I χ τ hτ r) _ _ (fun ix => evenEquiv_u I χ hτ r ix.1 ix.2)
      (evenOp_generates χ hτ r)
  · obtain ⟨r,rfl⟩ : ∃ r, d = 2*r+1 := ⟨d/2, by omega⟩
    exact generation_of_coordinates (oddEquiv I χ τ hτ (r+1)) _ _ (fun ix => oddEquiv_u I χ hτ r ix.1 ix.2)
      (oddOp_generates χ hτ (r+1))

end
end TYSemigroups.Diagram.RedSites
