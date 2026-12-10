import TYSemigroups.DirectedReassociation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The blocks and four-red obstruction in Proposition 3D.1 -/
open CategoryTheory
namespace TYSemigroups.DirectedReassociation
open Label
open scoped Classical
noncomputable section
variable {k : Type*} [Field k]

/-- Multiplicity of a channel in a finite graded object. -/
def multiplicity (X : Space k) (a : Label) := Fintype.card (X.index a)

@[simp] theorem multiplicity_strand (r s : Label) :
    multiplicity (strand k r) s = if r = s then 1 else 0 := by
  by_cases h : r = s
  · subst s
    change Fintype.card (PLift (r = r)) = _
    simp
  · haveI : IsEmpty (PLift (r = s)) := ⟨fun p => h p.down⟩
    change Fintype.card (PLift (r = s)) = _
    simp [h]

private theorem label_sum (f : Label → ℕ) : (∑ a, f a) = f unit + f localId + f red := by
  have hu : (Finset.univ : Finset Label) = {unit,localId,red} := by ext a; cases a <;> simp
  simp [hu, Nat.add_assoc]

private theorem tensor_mult (X Y : Space k) (r : Label) :
    multiplicity (tensor X Y) r =
      ∑ a, ∑ b, if Admissible a b r then multiplicity X a * multiplicity Y b else 0 := by
  classical
  change Fintype.card (Node X Y r) = _
  rw [Fintype.card_congr (nodeEquiv X Y r), Fintype.card_sigma]
  let ok := fun p : Label × Label => Admissible p.1 p.2 r
  let w := fun p : Label × Label => if ok p then multiplicity X p.1 * multiplicity Y p.2 else 0
  have h := Fintype.sum_subtype_add_sum_subtype ok w
  have zero : (∑ p : {v // ¬ok v}, w p.val) = 0 := Finset.sum_eq_zero (fun p _ => if_neg p.property)
  rw [zero, add_zero] at h
  change _ = ∑ a, ∑ b, w (a,b)
  rw [← Fintype.sum_prod_type, ← h]
  apply Finset.sum_congr rfl
  intro p _
  simp [w,p.property,ok,multiplicity]

/-- The multiplicities in degrees (1,e,m) are (2,2,0) in the left comb and
(1,3,0) in the balanced bracketing. -/
theorem four_red_multiplicities :
    let M := strand k red
    let L := tensor (tensor (tensor M M) M) M
    let R := tensor (tensor M M) (tensor M M)
    (multiplicity L unit, multiplicity L localId, multiplicity L red) = (2,2,0) ∧
    (multiplicity R unit, multiplicity R localId, multiplicity R red) = (1,3,0) := by
  classical
  simp [tensor_mult, label_sum, Admissible, preferred, multiplicity_strand]

/-- An isomorphism would have to preserve the dimension in the global-unit degree. -/
theorem four_red_not_iso :
    let M := strand k red
    ¬ Nonempty (tensor (tensor (tensor M M) M) M ≅ tensor (tensor M M) (tensor M M)) := by
  dsimp only
  rintro ⟨u⟩
  let M := strand k red
  let L := tensor (tensor (tensor M M) M) M
  let R := tensor (tensor M M) (tensor M M)
  let iso : Vec L unit ≃ₗ[k] Vec R unit :=
    LinearEquiv.ofLinear (u.hom unit) (u.inv unit)
      (congrFun u.inv_hom_id unit) (congrFun u.hom_inv_id unit)
  have he : multiplicity L unit = multiplicity R unit := by
    simpa [multiplicity, Vec, Module.finrank_fintype_fun_eq_card] using iso.finrank_eq
  have h := four_red_multiplicities (k := k)
  have hL : multiplicity L unit = 2 := congrArg Prod.fst h.1
  have hR : multiplicity R unit = 1 := congrArg Prod.fst h.2
  omega

/-- Conversely the four-red pentagon at the surviving e-channel detects η².
This uses the two composites of morphisms on an explicit source vector. -/
theorem sq_eq_one_of_four_red_pentagon {η : k}
    (h : let M := strand k red
      tensorMap (associator η M M M) (𝟙 M) ≫ associator η M (tensor M M) M ≫
        tensorMap (𝟙 M) (associator η M M M) =
      associator η (tensor M M) M M ≫ associator η M M (tensor M M)) :
    η^2 = 1 := by
  classical
  let M := strand k red
  let j : M.index red := ⟨rfl⟩
  let v := basis M red j
  let e : Admissible red red localId := Or.inl rfl
  let l : Admissible localId red red := Or.inl rfl
  let q : (tensor M (tensor M (tensor M M))).index localId :=
    ⟨red,red,j,⟨red,localId,j,⟨red,red,j,j,e⟩,Or.inl rfl⟩,e⟩
  let v₀ : Vec (tensor (tensor (tensor M M) M) M) localId := pair e (pair l (pair e v v) v) v
  have law := congrArg (fun f : tensor (tensor (tensor M M) M) M ⟶ tensor M (tensor M (tensor M M)) =>
    f localId v₀ q) h
  change tensorMap _ _ _ (associator _ _ _ _ _ (tensorMap _ _ _ v₀)) q =
    associator _ _ _ _ _ (associator _ _ _ _ _ v₀) q at law
  simp only [v₀, M, tensorMap_pair, associator_pair, preferred, true_and, dite_true, id_vec,
    map_smul, LinearMap.smul_apply, coeff, one_smul] at law
  change (η • η • pair e v (pair (Or.inl rfl) v (pair e v v))) q =
    (pair e v (pair (Or.inl rfl) v (pair e v v))) q at law
  simp only [v, pair_basis, Pi.smul_apply, smul_eq_mul] at law
  let t := tensor M (tensor M M)
  let y := pair (X := M) (Y := t) e (basis M red j) (basis t red q.j) q
  change η * (η * y) = y at law
  have hy : y = basis (tensor M t) localId q q := congrFun (pair_basis e j q.j) q
  rw [hy] at law
  change η * (η * basis _ _ q q) = basis _ _ q q at law
  simpa only [basis, Pi.basisFun_apply, Pi.single_eq_same, mul_one, pow_two] using law

/-- Exact parameter condition for the pentagon on all objects of the split category. -/
theorem pentagon_iff (η : k) :
    (∀ W X Y Z : Space k, tensorMap (associator η W X Y) (𝟙 Z) ≫
      associator η W (tensor X Y) Z ≫ tensorMap (𝟙 W) (associator η X Y Z) =
      associator η (tensor W X) Y Z ≫ associator η W X (tensor Y Z)) ↔ η^2 = 1 :=
  ⟨fun h => sq_eq_one_of_four_red_pentagon (h _ _ _ _), fun h => associator_pentagon h⟩

end
end TYSemigroups.DirectedReassociation
