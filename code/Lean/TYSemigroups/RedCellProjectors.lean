import TYSemigroups.RedCellColumns
import TYSemigroups.RedCellRoots
import TYSemigroups.RedCellUnits
import TYSemigroups.PrimitiveBlockProjector
import TYSemigroups.RedRootProjector

/-! The primitive central idempotent at an occurring root is the sum
of the corresponding diagonal tree pairs. -/
namespace TYSemigroups.Diagram.RedCells
open CategoryTheory RedPath
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex

noncomputable def rootIdempotent (W : Word S) (t : Option S) : End (Object.mk (R := D) W) :=
  ∑ j : (fixedComb D).Index W t, matrixUnit I χ τ W t j j

theorem allBlocks_rootIdempotent (W : Word S) (t : Option S) :
    RedBlocks.allBlocks I χ τ hτ W (rootIdempotent I χ τ W t) = Pi.single t 1 := by
  classical
  rw [rootIdempotent,map_sum]
  simp_rw [allBlocks_matrixUnit]
  funext s
  by_cases hs : s = t
  · subst s
    simp only [Finset.sum_apply, Pi.single_eq_same]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply,Matrix.stdBasisMatrix]
    · have hne (p : (fixedComb D).Index W t) : ¬ (p = i ∧ p = j) :=
        fun e => h (e.1.symm.trans e.2)
      simp [Matrix.sum_apply, Matrix.stdBasisMatrix, Matrix.one_apply, h, hne]
  · simp [Finset.sum_apply, Pi.single_eq_of_ne hs]

include hτ in
theorem sum_rootIdempotent (W : Word S) : ∑ t, rootIdempotent I χ τ W t = 1 := by
  apply (RedBlocks.allBlocks I χ τ hτ W).injective
  classical
  rw [map_sum,map_one]
  simp_rw [allBlocks_rootIdempotent]
  funext s
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ h; rw [Pi.single_eq_of_ne h.symm]
  · simp

include hτ in
theorem rootIdempotent_primitive (W : Word S) (t : Option S) [Nonempty ((fixedComb D).Index W t)] :
    IsPrimitiveCentralIdempotent (rootIdempotent I χ τ W t) := by
  apply IsPrimitiveCentralIdempotent.of_equiv (RedBlocks.allBlocks I χ τ hτ W).toRingEquiv
  change IsPrimitiveCentralIdempotent (RedBlocks.allBlocks I χ τ hτ W _)
  rw [allBlocks_rootIdempotent]
  exact single_identity_primitive (k := k) ((fixedComb D).Index W) t

include hτ in
theorem rootIdempotent_orthogonal (W : Word S) {s t : Option S} (h : s ≠ t) :
    rootIdempotent I χ τ W s * rootIdempotent I χ τ W t = 0 := by
  apply (RedBlocks.allBlocks I χ τ hτ W).injective
  rw [map_mul,map_zero,allBlocks_rootIdempotent,allBlocks_rootIdempotent]
  funext v
  by_cases hv : v = s
  · subst v; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hv]

include hτ in
/-- On the entire Hom-column of root s, the t-idempotent acts by the Kronecker delta. -/
theorem rootIdempotent_smul (W : Word S) (t s : Option S) (v : Column D W s) :
    rootIdempotent I χ τ W t • v = if s=t then v else 0 := by
  apply (columnCoordinates I χ τ hτ W s).injective
  rw [columnCoordinates_smul, allBlocks_rootIdempotent]
  by_cases h : s = t
  · subst s; simp
  · simp [h, Pi.single_eq_of_ne h]

include hτ in
/-- A nonzero root projector determines its root. -/
theorem rootIdempotent_eq_iff (W : Word S) {s t : Option S}
    [Nonempty ((fixedComb D).Index W s)] :
    rootIdempotent I χ τ W s = rootIdempotent I χ τ W t ↔ s = t := by
  constructor
  · intro he
    by_contra h
    have ho := rootIdempotent_orthogonal I χ τ hτ W h
    rw [← he, (rootIdempotent_primitive I χ τ hτ W s).idempotent] at ho
    exact (rootIdempotent_primitive I χ τ hτ W s).ne_zero ho
  · rintro rfl; rfl

include hτ in
/-- Every primitive central idempotent is the diagonal sum of an occurring root. -/
theorem exists_root_of_primitive (W : Word S) (y : End (Object.mk (R := D) W))
    (hy : IsPrimitiveCentralIdempotent y) :
    ∃ t : Option S, Nonempty ((fixedComb D).Index W t) ∧ y = rootIdempotent I χ τ W t := by
  classical
  let z := rootIdempotent I χ τ W
  have hs : ∑ t, z t = 1 := sum_rootIdempotent I χ τ hτ W
  obtain ⟨t,ht⟩ : ∃ t, y * z t ≠ 0 := by
    by_contra! h
    apply hy.ne_zero
    calc y = y * (∑ t, z t) := by rw [hs,mul_one]
         _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => h i
  have hn : Nonempty ((fixedComb D).Index W t) := by
    by_cases hn : Nonempty ((fixedComb D).Index W t)
    · exact hn
    · letI := not_nonempty_iff.mp hn
      exact False.elim (ht (by simp [z,rootIdempotent]))
  letI := hn
  have hz := rootIdempotent_primitive I χ τ hτ W t
  change IsPrimitiveCentralIdempotent (z t) at hz
  have hc := hy.central (z t)
  have hp : (y*z t)*(y*z t) = y*z t := by
    rw [mul_assoc, ← mul_assoc (z t) y, hc.symm.eq, mul_assoc y (z t),
      hz.idempotent, ← mul_assoc, hy.idempotent]
  have hc' (b) : Commute (y*z t) b := (hy.central b).mul_left (hz.central b)
  have left : (y*z t)*y = y*z t := by rw [mul_assoc,hc.symm.eq,← mul_assoc, hy.idempotent]
  have right : (y*z t)*z t = y*z t := by rw [mul_assoc,hz.idempotent]
  exact ⟨t,hn, ((hy.minimal _ hp hc' left).resolve_left ht).symm.trans
    ((hz.minimal _ hp hc' right).resolve_left ht)⟩

include hτ in
theorem primitive_iff_unique_root (W : Word S) (y : End (Object.mk (R := D) W)) :
    IsPrimitiveCentralIdempotent y ↔ ∃! t : Root D W, y = rootIdempotent I χ τ W t.1 := by
  constructor
  · intro hy
    obtain ⟨t,hn,ht⟩ := exists_root_of_primitive I χ τ hτ W y hy
    refine ⟨⟨t,hn⟩,ht,?_⟩
    intro s hs
    letI := s.property
    exact Subtype.ext ((rootIdempotent_eq_iff I χ τ hτ W).mp (hs.symm.trans ht))
  · rintro ⟨t,ht,_⟩
    letI := t.property
    rw [ht]
    exact rootIdempotent_primitive I χ τ hτ W t.1

include hτ in
/-- Odd degree, including degree one, has one occurring root. -/
theorem rootIdempotent_odd (r : ℕ) : rootIdempotent I χ τ (oddWord r) none = 1 := by
  classical
  apply (RedBlocks.allBlocks I χ τ hτ _).injective
  rw [map_one,allBlocks_rootIdempotent]
  funext s
  by_cases h : s = none
  · subst s; simp
  · letI := odd_other_empty D r s h
    exact Subsingleton.elim _ _

include hτ in
/-- In even degree the diagonal sum agrees in the diagram algebra with the
Fourier projection (6C.7). -/
theorem rootIdempotent_even (r : ℕ) (t : A) :
    rootIdempotent I χ τ (evenWord r) (some (I.incl t)) = RedSites.rootProjector D χ r t := by
  classical
  apply (RedBlocks.evenEquiv I χ τ hτ r).injective
  rw [RedSites.evenEquiv_rootProjector]
  funext u
  ext i j
  rw [RedBlocks.evenEquiv_entry, ← RedBlocks.allBlocks_entry, allBlocks_rootIdempotent]
  by_cases h : u = t
  · subst u
    simp [Matrix.one_apply]
  · have h' : some (I.incl u) ≠ some (I.incl t) := fun e => h (I.incl_injective (Option.some.inj e))
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
    rfl

end TYSemigroups.Diagram.RedCells
