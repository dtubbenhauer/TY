import TYSemigroups.BlackPowerCells
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The sandwich bimodule in Proposition 2E.7. Cutting and regluing the
root identifies the two tensor factors with actual splitting and fusion
Homs in the graded category. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical TensorProduct
variable {S k : Type*} [Field k] (M : Space S k) (t : S)
abbrev Row := M ⟶ strand t

def rowCoordinates : Row M t ≃ₗ[k] (Fiber M t → k) where
  toFun f i := (f i.val PUnit.unit).val
  invFun x j _ := if h : (M.X j).degree=t then ⟨x ⟨j,h⟩,fun h' => (h' h).elim⟩ else 0
  left_inv f := by
    apply Mat_.hom_ext; rintro j ⟨⟩; apply Subtype.ext
    by_cases h : (M.X j).degree=t
    · simp only [dif_pos h]
    · simp only [dif_neg h]; exact ((f j PUnit.unit).property h).symm
  right_inv v := by funext i; simp only [dif_pos i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowBasis : Basis (Fiber M t) k (Row M t) :=
  (Pi.basisFun k _).map (rowCoordinates M t).symm

theorem rowBasis_apply (v : Fiber M t) : rowBasis M t v = projection M v := by
  apply (rowCoordinates M t).injective
  rw [rowBasis,Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
  funext i
  change (Pi.single v (1:k) : Fiber M t → k) i = if i.val=v.val then 1 else 0
  simp [Pi.single_apply,Subtype.ext_iff,eq_comm]

def cellSpan : Submodule k (End M) :=
  Submodule.span k (Set.range fun x : Fiber M t × Fiber M t => treePair M x.1 x.2)

variable [Fintype S]
private theorem pairsIndependent :
    LinearIndependent k (fun x : Fiber M t × Fiber M t => treePair M x.1 x.2) := by
  let h := (treeBasis M).linearIndependent.comp (Sigma.mk t) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  have eq : (fun x : Fiber M t × Fiber M t => treePair M x.1 x.2) =
      (treeBasis M) ∘ (Sigma.mk t) := by
    funext x; exact (treeBasis_apply M t x.1 x.2).symm
  rw [eq]; exact h

def cellFactorization :
    Column M t ⊗[k] Row M t ≃ₗ[k] cellSpan M t :=
  ((columnBasis M t).tensorProduct (rowBasis M t)).equiv
    (Basis.span (pairsIndependent M t)) (Equiv.refl _)

theorem cellFactorization_pair (a b : Fiber M t) :
    (cellFactorization M t (inclusion M a ⊗ₜ[k] projection M b) : End M) = treePair M a b := by
  let B := (columnBasis M t).tensorProduct (rowBasis M t)
  have h : B (a,b) = inclusion M a ⊗ₜ[k] projection M b := by
    simp [B,Basis.tensorProduct_apply,columnBasis_apply,rowBasis_apply]
  rw [← h]
  exact (congrArg Subtype.val (Basis.equiv_apply B (a,b) _ (Equiv.refl _))).trans
    (Basis.span_apply (pairsIndependent M t) (a,b))

theorem cellFactorization_tmul (v : Column M t) (w : Row M t) :
    (cellFactorization M t (v ⊗ₜ[k] w) : End M) = w ≫ v := by
  have h : (cellSpan M t).subtype.comp (cellFactorization M t).toLinearMap =
      TensorProduct.lift (CategoryTheory.Linear.comp (S:=k) M (strand t) M).flip := by
    apply ((columnBasis M t).tensorProduct (rowBasis M t)).ext
    rintro ⟨a,b⟩
    simp only [Basis.tensorProduct_apply,columnBasis_apply,rowBasis_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,Submodule.subtype_apply,TensorProduct.lift.tmul,LinearMap.flip_apply]
    exact cellFactorization_pair M t a b
  exact DFunLike.congr_fun h _

theorem cellFactorization_left (f : End M) (v : Column M t ⊗[k] Row M t) :
    (cellFactorization M t (TensorProduct.map (Linear.rightComp k (strand t) f) LinearMap.id v) : End M) =
      f * (cellFactorization M t v : End M) := by
  refine TensorProduct.induction_on v (by simp) ?_ ?_
  · intro i p; simp only [TensorProduct.map_tmul,Linear.rightComp_apply,LinearMap.id_apply,cellFactorization_tmul]
    exact (Category.assoc p i f).symm
  · intro a b ha hb; simp only [map_add,Submodule.coe_add,mul_add,ha,hb]

theorem cellFactorization_right (f : End M) (v : Column M t ⊗[k] Row M t) :
    (cellFactorization M t (TensorProduct.map LinearMap.id (Linear.leftComp k (strand t) f) v) : End M) =
      (cellFactorization M t v : End M) * f := by
  refine TensorProduct.induction_on v (by simp) ?_ ?_
  · intro i p; simp only [TensorProduct.map_tmul,Linear.leftComp_apply,LinearMap.id_apply,cellFactorization_tmul]
    exact Category.assoc f p i
  · intro a b ha hb; simp only [map_add,Submodule.coe_add,add_mul,ha,hb]

end
end TYSemigroups.BlackGraded.Powers
