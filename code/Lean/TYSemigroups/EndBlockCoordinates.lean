import TYSemigroups.FixedBlockComposition
import TYSemigroups.MixedHomDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Algebra.Pi

/-! Block coordinates for multiplication of arbitrary presented word endomorphisms. -/
namespace TYSemigroups.Diagram.RedBlocks

open CategoryTheory
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Fintype A] [Semigroup S] [Fintype S] [Field k]
  (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
  (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ


attribute [local instance] CombFamily.finiteIndex

/-- The endomorphism object evaluated on every fixed-comb multiplicity space.
Multiplication on the source applies the right factor first. -/
noncomputable def allBlocks (W : Word S) :
    End (Object.mk (R := D) W) ≃ₐ[k] ((t : Option S) → Matrix ((fixedComb D).Index W t) ((fixedComb D).Index W t) k) := by
  classical
  let F : End (Object.mk (R := D) W) ≃ₗ[k] (∀ t, Module.End k ((fixedComb D).Index W t → k)) :=
    LinearEquiv.ofBijective (fixedTreeEvaluation I χ τ hτ W W) (fixedTreeEvaluation_bijective I χ τ hτ W W)
  let E : End (Object.mk (R := D) W) ≃ₐ[k] (∀ t, Module.End k ((fixedComb D).Index W t → k)) :=
    AlgEquiv.ofLinearEquiv F (funext (fixedTreeEvaluation_id I χ τ hτ W))
      (fun f g => funext (fixedTreeEvaluation_comp I χ τ hτ g f))
  exact E.trans (AlgEquiv.piCongrRight fun _ => LinearMap.toMatrixAlgEquiv')

theorem allBlocks_entry (W : Word S) (f : End (Object.mk (R := D) W))
    (t : Option S) (i j : (fixedComb D).Index W t) :
    allBlocks I χ τ hτ W f t i j = fixedCoefficients I χ τ hτ W W f ⟨t,j,i⟩ := by
  classical
  change LinearMap.toMatrixAlgEquiv' (fixedTreeEvaluation I χ τ hτ W W f t) i j = _
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  have hj : (fun z : (fixedComb D).Index W t => if z = j then (1 : k) else 0) = Pi.basisFun k _ j := by
    ext z
    simp [Pi.basisFun_apply, Pi.single_apply]
  rw [hj]
  exact congrFun ((TreeBasis.blockCoordinates k ((fixedComb D).Index W) ((fixedComb D).Index W)).apply_symm_apply
    (fixedCoefficients I χ τ hτ W W f)) ⟨t,j,i⟩

theorem allBlocks_matrixUnit (W : Word S) (p : FixedPairs I χ τ W W)
    (t : Option S) (i j : (fixedComb D).Index W t) :
    allBlocks I χ τ hτ W (fixedPairMap I χ τ W W p) t i j =
      if (⟨t,j,i⟩ : FixedPairs I χ τ W W) = p then 1 else 0 := by
  rw [allBlocks_entry]
  exact TreeBasis.matrixUnitImages_iff.mp (fixedPairImages I χ τ hτ W W) p ⟨t,j,i⟩

include hτ in
/-- The dimension input to the presentation, deduced from Proposition 5E.3. -/
theorem finrank_end_redPower (n : ℕ) (hn : 0 < n) :
    Module.finrank k (End (Object.mk (R := D) (Word.redPower n hn))) = Fintype.card A ^ (n-1) := by
  change Module.finrank k (Hom D _ _) = _
  rw [mixedWord_finrank I χ τ hτ]
  simp [mixedHomDimension, Nat.ne_of_gt hn, ← Nat.two_mul]

/-- A computed splitting-tree action determines an entire matrix column. -/
theorem coefficient_of_action (W : Word S) (f : End (Object.mk (R := D) W))
    (t : Option S) (x y i : (fixedComb D).Index W t) (c : k)
    (h : compQ D ((fixedComb D).J x) f = c • (fixedComb D).J y) :
    fixedCoefficients I χ τ hτ W W f ⟨t,x,i⟩ = if i = y then c else 0 := by
  classical
  change rootScalar I χ τ hτ t (compQ D (compQ D ((fixedComb D).J x) f) ((fixedComb D).P i)) = _
  rw [h, map_smul, LinearMap.smul_apply, map_smul]
  by_cases hi : i = y
  · subst i
    simp [(fixedComb D).cancel]
  · simp [hi, (fixedComb D).off y i (Ne.symm hi)]

section Restriction

/-- Restrict a product of matrix blocks to representatives of all its nonempty
blocks. The discarded factors are singleton algebras. -/
noncomputable def restrictProduct {R J L : Type*} [CommSemiring R] (M : L → Type*)
    [∀ t, Semiring (M t)] [∀ t, Algebra R (M t)] (r : J → L)
    (hr : Function.Injective r) (hz : ∀ t, t ∉ Set.range r → Subsingleton (M t)) :
    (∀ t, M t) ≃ₐ[R] ((j : J) → M (r j)) := by
  classical
  let f : (∀ t, M t) →ₐ[R] (∀ j, M (r j)) := {
    toFun := fun v j => v (r j)
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    funext t
    by_cases h : ∃ j, r j = t
    · obtain ⟨j,rfl⟩ := h
      exact congrFun huv j
    · exact (hz t h).elim _ _
  · intro u
    let v (t : L) : M t := if h : ∃ j, r j = t then h.choose_spec ▸ u h.choose else 0
    refine ⟨v,?_⟩
    funext j
    change v (r j) = _
    have h : ∃ i, r i = r j := ⟨j,rfl⟩
    simp only [v, dif_pos h]
    have e (i : J) (hi : r i = r j) : hi ▸ u i = u j := by
      obtain rfl := hr hi
      rfl
    exact e _ _

end Restriction
end TYSemigroups.Diagram.RedBlocks
