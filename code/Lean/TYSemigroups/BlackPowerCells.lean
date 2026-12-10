import TYSemigroups.BlackPowerColumns
import TYSemigroups.BlackGradedMonoidal

/-! # Sandwich and ordinary cellularity of the black powers (Proposition 2E.7)
All basis vectors are the projection-inclusion composites. On the left the
lower tuple is passive, on the right the upper tuple is passive. Consequently
the cells have the antichain order, with zero higher terms. The cellular
involution exchanges the two tuples. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical
variable {S k : Type*} [Field k] (M : Space S k)

def strandEndEquiv (t : S) : End (strand (k:=k) t) ≃ₐ[k] k := by
  let F := Algebra.ofId k (End (strand (k:=k) t))
  have entry (x : k) : (F x PUnit.unit PUnit.unit).val=x := by
    change ((algebraMap k (End (strand (k:=k) t)) x) PUnit.unit PUnit.unit).val=x
    rw [Algebra.algebraMap_eq_smul_one]
    change x * ((𝟙 (strand t : Space S k)) PUnit.unit PUnit.unit).val=x
    simp
  refine (AlgEquiv.ofBijective F ⟨fun x y h => ?_,fun f => ?_⟩).symm
  · simpa only [entry] using congrArg (fun g : End (strand (k:=k) t) => (g PUnit.unit PUnit.unit).val) h
  · exact ⟨(f PUnit.unit PUnit.unit).val,Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => Subtype.ext (entry _)⟩

/-- The scalar coefficient algebra at the actual empty boundary of the graded
monoidal category. This is B₀(M), for a normalized monoidal cocycle. -/
def emptyPowerEnd {T : Type*} [Monoid T] (ω : T → T → T → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω) :
    letI := BlackGraded.monoidal ω hω hn
    End (𝟙_ (Space T k)) ≃ₐ[k] k := strandEndEquiv (1:T)

section
variable [Fintype S]
abbrev Pairs := (t : S) × (Fiber M t × Fiber M t)

def treeBasis : Basis (Pairs M) k (End M) :=
  (Pi.basis fun t => Matrix.stdBasis k (Fiber M t) (Fiber M t)).map (blocks M).symm.toLinearEquiv

@[simp] theorem treeBasis_apply (t : S) (v u : Fiber M t) : treeBasis M ⟨t,v,u⟩ = treePair M v u := by
  rw [treeBasis,Basis.map_apply,Pi.basis_apply]
  change (blocks M).symm (Pi.single t (Matrix.stdBasis k _ _ (v,u))) = _
  rw [Matrix.stdBasis_eq_stdBasisMatrix,← treePair_single,AlgEquiv.symm_apply_apply]

/-- Omitting unoccupied roots gives exactly the same index set. -/
def occurringPairEquiv : ((t : Root M) × (Fiber M t.val × Fiber M t.val)) ≃ Pairs M where
  toFun p := ⟨p.1.val,p.2⟩
  invFun p := ⟨⟨p.1,⟨p.2.1⟩⟩,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cellBasis : Basis ((t : Root M) × (Fiber M t.val × Fiber M t.val)) k (End M) :=
  (treeBasis M).reindex (occurringPairEquiv M).symm

theorem cellBasis_apply (t : Root M) (v u : Fiber M t.val) :
    cellBasis M ⟨t,v,u⟩ = treePair M v u := by
  rw [cellBasis,Basis.reindex_apply]
  exact treeBasis_apply M t.val v u

end

theorem left_action (f : End M) {t : S} (v u : Fiber M t) :
    f * treePair M v u = ∑ q : Fiber M t, (blocks M f t q v) • treePair M q u := by
  apply (blocks M).injective
  simp only [map_mul,map_sum,map_smul,treePair_single]
  funext s
  by_cases h : s=t
  · subst s
    simp only [Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,Pi.single_eq_same]
    ext i j
    by_cases eq : j = u
    · subst j
      rw [Matrix.StdBasisMatrix.mul_right_apply_same]
      simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.stdBasisMatrix]
    · rw [Matrix.StdBasisMatrix.mul_right_apply_of_ne _ _ _ _ _ eq]
      simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.stdBasisMatrix,Ne.symm eq]
  · simp [Finset.sum_apply,Pi.single_eq_of_ne h]

def treeTranspose : End M →ₗ[k] End M where
  toFun f := (blocks M).symm fun t => (blocks M f t).transpose
  map_add' f g := by apply (blocks M).injective; ext; simp
  map_smul' x f := by apply (blocks M).injective; ext; simp

theorem treeTranspose_mul (f g : End M) :
    treeTranspose M (f*g) = treeTranspose M g * treeTranspose M f := by
  apply (blocks M).injective
  change blocks M ((blocks M).symm _) = blocks M ((blocks M).symm _ * (blocks M).symm _)
  simp only [AlgEquiv.apply_symm_apply, map_mul]
  funext t; exact Matrix.transpose_mul _ _

theorem treeTranspose_involutive : Function.Involutive (treeTranspose M) := by
  intro f; apply (blocks M).injective
  change blocks M ((blocks M).symm fun t => (blocks M ((blocks M).symm _) t).transpose) = _
  simp

@[simp] theorem treeTranspose_pair {t : S} (v u : Fiber M t) :
    treeTranspose M (treePair M v u) = treePair M u v := by
  apply (blocks M).injective
  change blocks M ((blocks M).symm _) = _
  simp only [AlgEquiv.apply_symm_apply,treePair_single]
  funext s
  by_cases h : s=t
  · subst s; simp [Matrix.transpose_stdBasisMatrix]
  · simp [Pi.single_eq_of_ne h]

theorem right_action (f : End M) {t : S} (v u : Fiber M t) :
    treePair M v u * f = ∑ q : Fiber M t, (blocks M f t u q) • treePair M v q := by
  apply (treeTranspose_involutive M).injective
  rw [treeTranspose_mul,treeTranspose_pair,map_sum,left_action]
  apply Finset.sum_congr rfl; intro q _
  rw [map_smul,treeTranspose_pair]
  change (blocks M ((blocks M).symm _) t q u) • _ = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

end
end TYSemigroups.BlackGraded.Powers
