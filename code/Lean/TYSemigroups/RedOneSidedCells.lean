import TYSemigroups.RedCellPairs

/-! # The left, right and intersection cells following Proposition 6D.1

Reachability uses nonzero coefficients under actual algebra multiplication
of the diagram basis. These formulas hold for every nonempty boundary word.
-/
open CategoryTheory
namespace TYSemigroups.Diagram.RedCells
open scoped Classical
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (H : (Fintype.card A : k) * τ^2 = 1) (W : Word S)
local notation "D" => globalRelations I χ τ
local notation "E" => matrixUnit I χ τ W
local notation "B" => fixedTreeBasis I χ τ H W W
attribute [local instance] CombFamily.finiteIndex

/-- Root together with the passive column tree. -/
def pairColumn (p : FixedPairs I χ τ W W) : Σ s, (fixedComb D).Index W s :=
  ⟨p.1, p.2.1⟩

def LeftReaches (p q : FixedPairs I χ τ W W) : Prop :=
  ∃ f : End (Object.mk (R := D) W), (B).repr (f * E p.1 p.2.2 p.2.1) q ≠ 0

theorem leftReaches_iff (p q : FixedPairs I χ τ W W) :
    LeftReaches I χ τ H W p q ↔ pairColumn I χ τ W p = pairColumn I χ τ W q := by
  rcases p with ⟨s, ℓ, μ⟩
  rcases q with ⟨t, κ, ν⟩
  constructor
  · rintro ⟨f,h⟩
    rw [repr_eq_entry, map_mul, allBlocks_matrixUnit] at h
    by_cases hs : t = s
    · subst t
      simp only [Pi.mul_apply, Pi.single_eq_same] at h
      have he : ℓ = κ := by
        by_contra hn
        apply h
        exact Matrix.StdBasisMatrix.mul_right_apply_of_ne (1:k) μ ℓ ν κ (Ne.symm hn) (RedBlocks.allBlocks I χ τ H W f s)
      subst κ; rfl
    · exact (h (by simp [Pi.single_eq_of_ne hs])).elim
  · intro h
    change Sigma.mk s ℓ = Sigma.mk t κ at h
    cases h
    refine ⟨E s ν μ, ?_⟩
    rw [matrixUnit_mul_same, if_pos rfl]
    rw [repr_eq_entry, allBlocks_matrixUnit, Pi.single_eq_same]
    simp [Matrix.stdBasisMatrix]

theorem leftCell_iff (p q : FixedPairs I χ τ W W) :
    (LeftReaches I χ τ H W p q ∧ LeftReaches I χ τ H W q p) ↔
      pairColumn I χ τ W p = pairColumn I χ τ W q := by
  rw [leftReaches_iff, leftReaches_iff]
  exact ⟨And.left, fun h => ⟨h,h.symm⟩⟩

/-- Root together with the passive row tree. -/
def pairRow (p : FixedPairs I χ τ W W) : Σ s, (fixedComb D).Index W s :=
  ⟨p.1, p.2.2⟩

def RightReaches (p q : FixedPairs I χ τ W W) : Prop :=
  ∃ f : End (Object.mk (R := D) W), (B).repr (E p.1 p.2.2 p.2.1 * f) q ≠ 0

theorem rightReaches_iff (p q : FixedPairs I χ τ W W) :
    RightReaches I χ τ H W p q ↔ pairRow I χ τ W p = pairRow I χ τ W q := by
  rcases p with ⟨s, ℓ, μ⟩
  rcases q with ⟨t, κ, ν⟩
  constructor
  · rintro ⟨f,h⟩
    rw [repr_eq_entry, map_mul, allBlocks_matrixUnit] at h
    by_cases hs : t = s
    · subst t
      simp only [Pi.mul_apply, Pi.single_eq_same] at h
      have he : μ = ν := by
        by_contra hn
        apply h
        exact Matrix.StdBasisMatrix.mul_left_apply_of_ne (1:k) μ ℓ ν κ (Ne.symm hn) (RedBlocks.allBlocks I χ τ H W f s)
      subst ν; rfl
    · exact (h (by simp [Pi.single_eq_of_ne hs])).elim
  · intro h
    change Sigma.mk s μ = Sigma.mk t ν at h
    cases h
    refine ⟨E s ℓ κ, ?_⟩
    rw [matrixUnit_mul_same, if_pos rfl]
    rw [repr_eq_entry, allBlocks_matrixUnit, Pi.single_eq_same]
    simp [Matrix.stdBasisMatrix]

theorem rightCell_iff (p q : FixedPairs I χ τ W W) :
    (RightReaches I χ τ H W p q ∧ RightReaches I χ τ H W q p) ↔
      pairRow I χ τ W p = pairRow I χ τ W q := by
  rw [rightReaches_iff, rightReaches_iff]
  exact ⟨And.left, fun h => ⟨h,h.symm⟩⟩

/-- An intersection of the two one-sided cells has just one basis element. -/
theorem hCell_iff (p q : FixedPairs I χ τ W W) :
    ((LeftReaches I χ τ H W p q ∧ LeftReaches I χ τ H W q p) ∧
     (RightReaches I χ τ H W p q ∧ RightReaches I χ τ H W q p)) ↔ p = q := by
  rw [leftCell_iff, rightCell_iff]
  rcases p with ⟨s,ℓ,μ⟩
  rcases q with ⟨t,κ,ν⟩
  constructor
  · rintro ⟨hc,hr⟩
    change Sigma.mk s ℓ = Sigma.mk t κ at hc
    cases hc
    change Sigma.mk s μ = Sigma.mk s ν at hr
    cases hr
    rfl
  · rintro ⟨⟩
    exact ⟨rfl,rfl⟩

end TYSemigroups.Diagram.RedCells
