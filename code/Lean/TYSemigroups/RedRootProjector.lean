import TYSemigroups.RedClockGeneration
import TYSemigroups.RedDiagramGeneration

/-! The partial products of odd-site clocks and the last prefix projector. -/

namespace TYSemigroups.Diagram.RedSites
open RedClock
noncomputable section
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k) (χ : TYBicharacter A k)

/-- The product of the first j odd-site diagrams in an even power of length 2r+2. -/
def prefixProduct (r : ℕ) (x : A) : (j : ℕ) → j ≤ r+1 → B R (2*r)
  | 0, _ => 1
  | j+1, hj => prefixProduct r x j (by omega) * u R χ (2*r) ⟨2*j,by omega⟩ x

/-- The Fourier projector in (6C.7), using the full product of odd-site operators. -/
def rootProjector (r : ℕ) (t : A) : B R (2*r) :=
  (Fintype.card A : k)⁻¹ • ∑ x : A, (χ.value x t)⁻¹ • prefixProduct R χ r x (r+1) le_rfl

variable {R}
private theorem prefixProduct_map {r : ℕ} (E : B R (2*r) →ₐ[k] Blocks k A A r)
    (hu : ∀ i x, E (u R χ (2*r) i x) = evenOp χ r i x) (x : A) (j : ℕ) (hj : j ≤ r+1) :
    E (prefixProduct R χ r x j hj) = clock χ (fun t a => prefixLabel t a j) x := by
  induction j with
  | zero =>
    rw [prefixProduct, map_one]
    exact (prefixClock_zero χ id x).symm
  | succ j ih =>
    rw [prefixProduct, map_mul, ih (by omega), hu]
    simpa [evenOp, operator] using (prefixClock_succ (r := r) χ (id : A → A) j x).symm

private theorem rootProjector_map {r : ℕ} (E : B R (2*r) →ₐ[k] Blocks k A A r)
    (hu : ∀ i x, E (u R χ (2*r) i x) = evenOp χ r i x)
    {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1) (t : A) :
    E (rootProjector R χ r t) = Pi.single t 1 := by
  let f (s : A) (_ : Path A r) := s
  have hf : (fun (t : A) (a : Path A r) => prefixLabel t a (r+1)) = f := by
    funext t a
    simp [prefixLabel,f]
  rw [rootProjector, map_smul, map_sum, ← eq_inv_of_mul_eq_one_right hτ]
  simp only [map_smul, prefixProduct_map χ E hu, hf, clock_projection χ hτ f]
  funext s
  by_cases h : s = t
  · subst s
    simp [f, Matrix.diagonal_one]
  · rw [Pi.single_eq_of_ne h]
    simp [f, h]

variable [Fintype S] (I) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

/-- The product through the j-th odd site measures the root of the first 2j strands. -/
theorem evenEquiv_prefixProduct (r j : ℕ) (hj : j ≤ r+1) (x : A) :
    RedBlocks.evenEquiv I χ τ hτ r (prefixProduct D χ r x j hj) =
      clock χ (fun t a => prefixLabel t a j) x :=
  prefixProduct_map (R := D) χ (RedBlocks.evenEquiv I χ τ hτ r).toAlgHom (evenEquiv_u I χ hτ r) x j hj

/-- (6C.7). The Fourier sum in the diagram algebra acts by the identity
on root t and by zero on every other root. -/
theorem evenEquiv_rootProjector (r : ℕ) (t : A) :
    RedBlocks.evenEquiv I χ τ hτ r (rootProjector D χ r t) = Pi.single t 1 :=
  rootProjector_map (R := D) χ (RedBlocks.evenEquiv I χ τ hτ r).toAlgHom (evenEquiv_u I χ hτ r) hτ t

end
end TYSemigroups.Diagram.RedSites
