import TYSemigroups.FixedBlockComposition
import Mathlib.Tactic.DeriveFintype

/-! # Directed reassociation for the full idempotent-monoid rule

Proposition 3D.1 uses finite graded coordinate spaces. A tensor basis remembers
both child coordinates and its output label. The red-red product retains both
black outputs; only the reassociation map can kill a channel. -/

open CategoryTheory
namespace TYSemigroups.DirectedReassociation
noncomputable section

inductive Label | unit | localId | red deriving DecidableEq, Fintype
open Label

/-- The output retained by directed reassociation. -/
def preferred : Label → Label → Label
  | unit, y => y
  | x, unit => x
  | red, localId | localId, red => red
  | _, _ => localId

@[simp] theorem preferred_assoc (a b c : Label) :
    preferred (preferred a b) c = preferred a (preferred b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The full rule has one additional output: the global unit in the red square. -/
def Admissible (a b t : Label) : Prop :=
  preferred a b = t ∨ (a = red ∧ b = red ∧ t = unit)

def coeff {k : Type*} [Field k] (η : k) : Label → Label → Label → k
  | red, red, red => η
  | _, _, _ => 1

theorem coefficient_pentagon {k : Type*} [Field k] {η : k} (hη : η^2 = 1) (a b c d : Label) :
    coeff η a b c * coeff η a (preferred b c) d * coeff η b c d =
      coeff η (preferred a b) c d * coeff η a b (preferred c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [coeff, preferred, ← pow_two, hη]

variable {k : Type*} [Field k]
abbrev Space (k : Type*) [Field k] := Diagram.ChannelFamily.{0} Label k

/-- One summand in the product of finite graded spaces, including its two leaves. -/
structure Node (X Y : Space k) (t : Label) where
  a : Label
  b : Label
  i : X.index a
  j : Y.index b
  edge : Admissible a b t

def nodeEquiv (X Y : Space k) (t : Label) :
    Node X Y t ≃ Σ u : {p : Label × Label // Admissible p.1 p.2 t}, X.index u.1.1 × Y.index u.1.2 where
  toFun c := ⟨⟨(c.a,c.b),c.edge⟩,c.i,c.j⟩
  invFun c := ⟨c.1.val.1,c.1.val.2,c.2.1,c.2.2,c.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (X Y : Space k) (t : Label) : Fintype (Node X Y t) := by
  classical exact Fintype.ofEquiv _ (nodeEquiv X Y t).symm

def tensor (X Y : Space k) : Space k where index := Node X Y

abbrev Vec (X : Space k) (t : Label) := X.index t → k
abbrev basis (X : Space k) (a : Label) := Pi.basisFun k (X.index a)

/-- Include a pair of vectors in the indicated tensor channel. -/
def pair {X Y : Space k} {a b o : Label} (e : Admissible a b o) :
    Vec X a →ₗ[k] Vec Y b →ₗ[k] Vec (tensor X Y) o :=
  (basis X a).constr k (fun i => (basis Y b).constr k (fun j =>
    basis (tensor X Y) o ⟨a,b,i,j,e⟩))

@[simp] theorem pair_basis {X Y : Space k} {a b o : Label} (e : Admissible a b o)
    (i : X.index a) (j : Y.index b) :
    pair e (basis X a i) (basis Y b j) = basis (tensor X Y) o ⟨a,b,i,j,e⟩ := by
  simp only [pair, Basis.constr_basis]

def tensorMap {X Y X' Y' : Space k} (f : X ⟶ X') (g : Y ⟶ Y') : tensor X Y ⟶ tensor X' Y' :=
  fun o => (basis (tensor X Y) o).constr k (fun p =>
    pair p.edge (f _ (basis X p.a p.i)) (g _ (basis Y p.b p.j)))

@[simp] theorem tensorMap_pair {X Y X' Y' : Space k} (f : X ⟶ X') (g : Y ⟶ Y')
    {a b o : Label} (e : Admissible a b o) (v : Vec X a) (w : Vec Y b) :
    tensorMap f g o (pair e v w) = pair e (f a v) (g b w) := by
  rw [← (basis X a).sum_repr v, ← (basis Y b).sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    pair_basis, tensorMap, Basis.constr_basis]

theorem tensorMap_id (X Y : Space k) : tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) := by
  funext o; apply (basis (tensor X Y) o).ext; intro x
  obtain ⟨a,b,i,j,e⟩ := x
  change _ = basis _ _ _
  rw [← pair_basis, tensorMap_pair]
  rfl

theorem tensorMap_comp {X Y X' Y' X'' Y'' : Space k} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : X' ⟶ X'') (j : Y' ⟶ Y'') :
    tensorMap (f ≫ h) (g ≫ j) = tensorMap f g ≫ tensorMap h j := by
  funext o; apply (basis (tensor X Y) o).ext; rintro ⟨a,b,i,q,e⟩
  change tensorMap (f ≫ h) (g ≫ j) o (basis (tensor X Y) o ⟨a,b,i,q,e⟩) =
    tensorMap h j o (tensorMap f g o (basis (tensor X Y) o ⟨a,b,i,q,e⟩))
  rw [← pair_basis e i q, tensorMap_pair, tensorMap_pair, tensorMap_pair]
  rfl

/-- The map on each source splitting-tree column. The target tree has the
same leaves, and both its visited channels are the preferred ones. -/
def associator (η : k) (X Y Z : Space k) : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) := by
  classical
  exact fun o => (basis (tensor (tensor X Y) Z) o).constr k (fun p =>
    if h : preferred p.i.a p.i.b = p.a ∧ preferred p.a p.b = o then
      coeff η p.i.a p.i.b p.b • basis (tensor X (tensor Y Z)) o
        ⟨p.i.a,preferred p.i.b p.b,p.i.i,⟨p.i.b,p.b,p.i.j,p.j,Or.inl rfl⟩,
          Or.inl (by rw [← preferred_assoc, h.1, h.2])⟩
    else 0)

theorem associator_column (η : k) (X Y Z : Space k) {o : Label} (p : Node (tensor X Y) Z o) :
    associator η X Y Z o (basis _ o p) =
      if h : preferred p.i.a p.i.b = p.a ∧ preferred p.a p.b = o then
        coeff η p.i.a p.i.b p.b • basis (tensor X (tensor Y Z)) o
          ⟨p.i.a,preferred p.i.b p.b,p.i.i,⟨p.i.b,p.b,p.i.j,p.j,Or.inl rfl⟩,
            Or.inl (by rw [← preferred_assoc, h.1, h.2])⟩
      else 0 := by simp only [associator, Basis.constr_basis]

theorem associator_pair (η : k) (X Y Z : Space k) {a b c e t : Label}
    (u : Admissible a b e) (v : Admissible e c t)
    (x : Vec X a) (y : Vec Y b) (z : Vec Z c) :
    associator η X Y Z t (pair v (pair u x y) z) =
      if h : preferred a b = e ∧ preferred e c = t then
        coeff η a b c • pair (Or.inl (by rw [← preferred_assoc, h.1, h.2])) x
          (pair (Or.inl rfl : Admissible b c (preferred b c)) y z)
      else 0 := by
  classical
  by_cases h : preferred a b = e ∧ preferred e c = t
  · rw [dif_pos h, ← (basis X a).sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [smul_comm (coeff η a b c)]
    congr 1
    rw [← (basis Y b).sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_comm (coeff η a b c)]
    congr 1
    rw [← (basis Z c).sum_repr z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [smul_comm (coeff η a b c)]
    congr 1
    simp only [pair_basis, associator_column, h, true_and, dite_true]
  · rw [dif_neg h, ← (basis X a).sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_eq_zero; intro i _
    apply smul_eq_zero_of_right
    rw [← (basis Y b).sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_eq_zero; intro j _
    apply smul_eq_zero_of_right
    rw [← (basis Z c).sum_repr z]
    simp only [map_sum, map_smul, pair_basis, associator_column, h, dite_false, smul_zero,
      Finset.sum_const_zero]

theorem associator_natural (η : k) {X Y Z X' Y' Z' : Space k}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorMap (tensorMap f g) h ≫ associator η X' Y' Z' =
      associator η X Y Z ≫ tensorMap f (tensorMap g h) := by
  classical
  funext t; apply (basis _ t).ext
  rintro ⟨e,c,⟨a,b,x,y,u⟩,z,v⟩
  change associator _ _ _ _ _ (tensorMap _ _ _ (basis _ _ _)) =
    tensorMap _ _ _ (associator _ _ _ _ _ (basis _ _ _))
  rw [← pair_basis, ← pair_basis, tensorMap_pair, tensorMap_pair,
    associator_pair, associator_pair]
  split <;> simp only [map_smul, map_zero, tensorMap_pair]

@[simp] theorem id_vec (X : Space k) (a : Label) (v : Vec X a) :
    (𝟙 X : X ⟶ X) a v = v := rfl

/-- The directed pentagon as a morphism equality for arbitrary finite graded
objects. The four-red case is where the scalar condition enters. -/
theorem associator_pentagon {η : k} (hη : η^2 = 1) (W X Y Z : Space k) :
    tensorMap (associator η W X Y) (𝟙 Z) ≫ associator η W (tensor X Y) Z ≫
      tensorMap (𝟙 W) (associator η X Y Z) =
    associator η (tensor W X) Y Z ≫ associator η W X (tensor Y Z) := by
  classical
  funext o; apply (basis _ o).ext
  rintro ⟨f,d,⟨e,c,⟨a,b,w,x,hab⟩,y,hec⟩,z,hfd⟩
  change tensorMap _ _ _ (associator _ _ _ _ _ (tensorMap _ _ _ (basis _ _ _))) =
    associator _ _ _ _ _ (associator _ _ _ _ _ (basis _ _ _))
  rw [← pair_basis, ← pair_basis, ← pair_basis, tensorMap_pair]
  change tensorMap _ _ _ (associator _ _ _ _ _ (pair _ (associator _ _ _ _ _ _) (basis Z d z))) = _
  by_cases h₁ : preferred a b = e <;> by_cases h₂ : preferred e c = f <;>
    by_cases h₃ : preferred f d = o <;>
    simp_all only [associator_pair, tensorMap_pair, and_self, and_false, false_and,
      true_and, and_true, dite_true, dite_false, map_smul, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply, zero_smul, smul_zero, preferred_assoc, smul_smul]
  all_goals
    first | rfl | subst_vars
  all_goals
    simp_all only [associator_pair, tensorMap_pair, preferred_assoc, smul_smul,
      true_and, and_true, false_and, and_false, dite_true, dite_false, map_zero, map_smul, id_vec,
      LinearMap.zero_apply, LinearMap.smul_apply, smul_zero]
  all_goals
    congr 1
    · simpa only [mul_comm, mul_left_comm, mul_assoc] using coefficient_pentagon hη a b c d
    · cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- A simple object is the graded line supported in degree s. -/
def strand (k : Type*) [Field k] (s : Label) : Space k where
  index t := PLift (s = t)
  finiteIndex _ := by classical infer_instance

private theorem alpha_middle_global (η : k) (v : Vec (tensor (tensor (strand k red) (strand k unit))
    (strand k red)) unit) :
    associator η (strand k red) (strand k unit) (strand k red) unit v = 0 := by
  suffices h : associator η (strand k red) (strand k unit) (strand k red) unit = 0 by
    rw [h]; rfl
  apply (basis _ unit).ext
  rintro ⟨e,c,⟨a,b,⟨rfl⟩,⟨rfl⟩,hab⟩,⟨rfl⟩,hec⟩
  cases e <;> simp only [associator, Basis.constr_basis, preferred, reduceCtorEq,
    false_and, and_false, dite_false, LinearMap.zero_apply]

/-- Even allowing arbitrary maps in the directions of the skew unitors, the
middle-unit triangle cannot be the identity on the global channel of m². -/
theorem noSkewUnit (η : k) (l : tensor (strand k unit) (strand k red) ⟶ strand k red)
    (r : strand k red ⟶ tensor (strand k red) (strand k unit)) :
    tensorMap r (𝟙 (strand k red)) ≫ associator η (strand k red) (strand k unit) (strand k red) ≫
      tensorMap (𝟙 (strand k red)) l ≠ 𝟙 (tensor (strand k red) (strand k red)) := by
  classical
  intro h
  let q : (tensor (strand k red) (strand k red)).index unit :=
    ⟨red,red,⟨rfl⟩,⟨rfl⟩,Or.inr ⟨rfl,rfl,rfl⟩⟩
  have z := congrArg (fun f : tensor (strand k red) (strand k red) ⟶ tensor (strand k red) (strand k red) =>
    f unit (basis _ unit q) q) h
  change tensorMap _ _ _ (associator _ _ _ _ _ _) q = basis _ _ q q at z
  rw [alpha_middle_global, map_zero] at z
  exact zero_ne_one (by simpa only [basis, Pi.basisFun_apply, Pi.single_eq_same, Pi.zero_apply] using z)

end
end TYSemigroups.DirectedReassociation
