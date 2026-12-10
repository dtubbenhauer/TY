import TYSemigroups.SixStrandPauli
import TYSemigroups.RedProjectorAction
import TYSemigroups.RedCellUnits
import TYSemigroups.RedRootProjector
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Example 6F.2 on six actual red strands

Coordinates are the prefix labels after two and four strands. In a tree
matrix unit the first argument is the target path and the second the source.
The displayed products are elements of the diagram endomorphism algebra. -/
namespace TYSemigroups.Diagram.SixStrandPauli
open ComplexOrderTwo RedClock RedBlocks RedSites RedPath
open scoped Classical
noncomputable section
private theorem groupCard : Fintype.card C₂ = 2 := by decide
private theorem inv_generator : g⁻¹=g := by decide
local instance : DecidableEq C₂ := fun a b => Classical.propDecidable (a=b)
variable {S : Type*} [Semigroup S] [Fintype S] (I : GroupIdeal C₂ S) {τ : ℂ}
    (H : (Fintype.card C₂ : ℂ) * τ^2 = 1)
local notation "D" => globalRelations I bicharacter τ
local notation "E" => evenEquiv I bicharacter τ H 2
local notation "s[" i "]" => u D bicharacter 4 i g

def pairUnit (t : C₂) (row col : Path C₂ 2) : B D 4 :=
  fixedPairMap I bicharacter τ _ _
    ⟨some (I.incl t), evenIndexEquiv D 2 t col, evenIndexEquiv D 2 t row⟩

def pathProjector (t : C₂) : B D 4 := e D 4 0 1 * e D 4 2 1 * e D 4 4 t

def forwardPair (t : C₂) : B D 4 := s[1] * s[3] * pathProjector I (τ:=τ) t
def backwardPair (t : C₂) : B D 4 := pathProjector I (τ:=τ) t * s[3] * s[1]

include H in
private theorem mapped_unit (t : C₂) (r c : Path C₂ 2) :
    E (pairUnit I (τ:=τ) t r c) = Pi.single t (Matrix.stdBasisMatrix r c 1) := by
  exact evenEquiv_matrixUnit I bicharacter τ H 2 t c r

include H in
private theorem diagonal_site (j : Fin 3) (b t : C₂) :
    E (e D 4 ⟨2*j,by omega⟩ b) t = Matrix.diagonal (fun a =>
      if (prefixLabel t a j)⁻¹ * prefixLabel t a (j+1) = b then 1 else 0) := by
  ext x y
  rw [evenEquiv_e_entry]
  by_cases h : x=y <;> simp [projectorEntry, Matrix.diagonal_apply, h]

section
variable {P : Type*} [Fintype P] [DecidableEq P]
private theorem matrixUnit_mulVec (r c : P) (a : P → ℂ) :
    (Matrix.stdBasisMatrix r c (1:ℂ)).mulVecLin a = a c • (Pi.single r (1:ℂ) : P → ℂ) := by
  funext i
  by_cases hi : r=i
  · subst i
    simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.stdBasisMatrix]
  · simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.stdBasisMatrix,hi,
      Pi.single_apply, Ne.symm hi]

private theorem matrixUnit_finrank (r c : P) :
    Module.finrank ℂ (LinearMap.range (Matrix.stdBasisMatrix r c (1:ℂ)).mulVecLin) = 1 := by
  have span : LinearMap.range (Matrix.stdBasisMatrix r c (1:ℂ)).mulVecLin =
      Submodule.span ℂ {Pi.single r (1:ℂ)} := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      rw [matrixUnit_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · intro hx
      obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨Pi.single c v,by rw [matrixUnit_mulVec,Pi.single_eq_same]⟩
  rw [span]
  apply finrank_span_singleton
  intro eq
  simpa using congrFun eq r
end

private theorem constant_one (x : Path C₂ 2) :
    (fun _ : Fin 2 => (1:C₂)) = x ↔ x 0 = 1 ∧ x 1 = 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h,k⟩; funext i; fin_cases i <;> first | exact h.symm | exact k.symm

include H in
/-- The three disjoint projectors select the two trivial prefix labels in
the single root block t. -/
theorem pathProjector_eq (t : C₂) :
    pathProjector I (τ:=τ) t = pairUnit I t (fun _ => 1) (fun _ => 1) := by
  apply (E).injective
  rw [pathProjector,map_mul,map_mul,mapped_unit I H]
  funext v
  simp only [Pi.mul_apply]
  rw [show (0:Fin 5) = ⟨2*(0:Fin 3).val,by omega⟩ from rfl,
    show (2:Fin 5) = ⟨2*(1:Fin 3).val,by omega⟩ from rfl,
    show (4:Fin 5) = ⟨2*(2:Fin 3).val,by omega⟩ from rfl,
    diagonal_site I H (0 : Fin 3),diagonal_site I H (1 : Fin 3),diagonal_site I H (2 : Fin 3)]
  ext x y
  by_cases hv : v=t
  · subst v
    simp only [Pi.single_eq_same, Matrix.diagonal_mul_diagonal]
    by_cases hxy : x=y
    · subst y
      by_cases h : x 0=1 <;> by_cases h' : x 1=1 <;>
        simp [Matrix.diagonal_apply, Matrix.stdBasisMatrix, constant_one, prefixLabel,h,h',
          show (2:Fin 3).val=2 by rfl]
    · have d : ¬ ((fun _ : Fin 2 => (1:C₂)) = x ∧ (fun _ : Fin 2 => (1:C₂)) = y) :=
        fun ⟨a,b⟩ => hxy (a.symm.trans b)
      simp [Matrix.diagonal_apply,Matrix.stdBasisMatrix,hxy,d]
  · rw [Pi.single_eq_of_ne hv]
    simp only [Matrix.diagonal_mul_diagonal]
    by_cases hxy : x=y
    · subst y
      by_cases h : x 0=1 <;> by_cases h' : x 1=1 <;>
        simp [Matrix.diagonal_apply, prefixLabel, h,h',hv, show (2:Fin 3).val=2 by rfl]
    · simp [Matrix.diagonal_apply,hxy]

private def flip (j : Fin 2) (a : Path C₂ 2) : Path C₂ 2 :=
  Function.update a j (g*a j)

private theorem flip_twice (j : Fin 2) (a : Path C₂ 2) : flip j (flip j a) = a := by
  funext i
  by_cases h : i=j
  · subst i; simp [flip,← mul_assoc]
  · simp [flip,Function.update_of_ne h]

private theorem shift_entry (j : Fin 2) (v : C₂) (x y : Path C₂ 2) :
    evenOp bicharacter 2 ⟨2*j+1,by omega⟩ g v x y = if x = flip j y then 1 else 0 := by
  fin_cases j <;> simp [evenOp,operator,shift,flip,inv_generator, Fin.isValue]

include H in
private theorem shift_row (j : Fin 2) (t : C₂) (r c : Path C₂ 2) :
    s[⟨2*j+1,by omega⟩] * pairUnit I (τ:=τ) t r c = pairUnit I t (flip j r) c := by
  apply (E).injective
  rw [map_mul,mapped_unit I H,mapped_unit I H,evenEquiv_u]
  funext v
  simp only [Pi.mul_apply]
  by_cases ht : v=t
  · subst v
    rw [Pi.single_eq_same,Pi.single_eq_same]
    ext x y
    by_cases h : y=c
    · subst y
      rw [Matrix.StdBasisMatrix.mul_right_apply_same]
      simp [shift_entry, Matrix.stdBasisMatrix,eq_comm]
    · rw [Matrix.StdBasisMatrix.mul_right_apply_of_ne _ _ _ _ _ h]
      simp [Matrix.stdBasisMatrix, Ne.symm h]
  · simp [Pi.single_eq_of_ne ht]

include H in
private theorem shift_col (j : Fin 2) (t : C₂) (r c : Path C₂ 2) :
    pairUnit I (τ:=τ) t r c * s[⟨2*j+1,by omega⟩] = pairUnit I t r (flip j c) := by
  apply (E).injective
  rw [map_mul,mapped_unit I H,mapped_unit I H,evenEquiv_u]
  funext v
  simp only [Pi.mul_apply]
  by_cases ht : v=t
  · subst v
    rw [Pi.single_eq_same,Pi.single_eq_same]
    ext x y
    by_cases h : x=r
    · subst x
      have iff : c = flip j y ↔ flip j c = y := by
        constructor
        · rintro rfl; exact flip_twice _ _
        · rintro rfl; exact (flip_twice _ _).symm
      rw [Matrix.StdBasisMatrix.mul_left_apply_same]
      simp [shift_entry, Matrix.stdBasisMatrix,iff]
    · rw [Matrix.StdBasisMatrix.mul_left_apply_of_ne _ _ _ _ _ h]
      simp [Matrix.stdBasisMatrix, Ne.symm h]
  · simp [Pi.single_eq_of_ne ht]

private theorem both_flips : flip 0 (flip 1 (fun _ => 1)) = fun _ => g := by
  funext i
  fin_cases i <;> simp [flip,Function.update]

include H in
theorem forwardPair_eq (t : C₂) :
    forwardPair I (τ:=τ) t = pairUnit I t (fun _ => g) (fun _ => 1) := by
  rw [forwardPair, mul_assoc, pathProjector_eq I H, show (3:Fin 5) = ⟨2*(1:Fin 2).val+1,by omega⟩ from rfl,
    show (1:Fin 5) = ⟨2*(0:Fin 2).val+1,by omega⟩ from rfl,shift_row I H,shift_row I H,both_flips]

include H in
theorem backwardPair_eq (t : C₂) :
    backwardPair I (τ:=τ) t = pairUnit I t (fun _ => 1) (fun _ => g) := by
  rw [backwardPair,pathProjector_eq I H, show (3:Fin 5) = ⟨2*(1:Fin 2).val+1,by omega⟩ from rfl,
    show (1:Fin 5) = ⟨2*(0:Fin 2).val+1,by omega⟩ from rfl,shift_col I H,shift_col I H,both_flips]


private theorem pairUnit_mul (t : C₂) (p q r v : Path C₂ 2) :
    pairUnit I (τ:=τ) t p q * pairUnit I t r v =
      if q=r then pairUnit I t p v else 0 := by
  let j := evenIndexEquiv D 2 t
  let z := some (I.incl t)
  change RedCells.matrixUnit I bicharacter τ (evenWord 2) z (j p) (j q) *
    RedCells.matrixUnit I bicharacter τ _ z (j r) (j v) = _
  rw [RedCells.matrixUnit_mul_same]
  by_cases h : q=r
  · subst r; simp [pairUnit,RedCells.matrixUnit,j,z]
  · simp [h, j.injective.ne h]

private theorem onePath_ne_gPath : (fun _ : Fin 2 => (1:C₂)) ≠ fun _ => g :=
  fun h => g_ne_one (congrFun h 0).symm

include H in
theorem rankOne_products (t : C₂) :
    (forwardPair I (τ:=τ) t)^2 = 0 ∧
      backwardPair I (τ:=τ) t * forwardPair I t = pathProjector I t ∧
      forwardPair I (τ:=τ) t * backwardPair I t = pairUnit I t (fun _ => g) (fun _ => g) := by
  simp only [pow_two,forwardPair_eq I H,backwardPair_eq I H,pathProjector_eq I H,
    pairUnit_mul,onePath_ne_gPath,if_true,if_false,and_self]

include H in
private theorem pairUnit_range_finrank (t v : C₂) (r c : Path C₂ 2) :
    Module.finrank ℂ (LinearMap.range ((E (pairUnit I t r c) v).mulVecLin)) = if v=t then 1 else 0 := by
  rw [mapped_unit I H]
  by_cases h : v=t
  · subst v
    rw [Pi.single_eq_same,if_pos rfl]
    exact matrixUnit_finrank _ _
  · rw [Pi.single_eq_of_ne h, if_neg h]
    simp

include H in
/-- Each of the three diagrams has a one-dimensional image on the splitting
columns at its root and vanishes on the other block. -/
theorem rankOne_images (t v : C₂) :
    let dim := fun f : B D 4 => Module.finrank ℂ (LinearMap.range ((E f v).mulVecLin))
    dim (pathProjector I t) = (if v=t then 1 else 0) ∧
    dim (forwardPair I t) = (if v=t then 1 else 0) ∧
    dim (backwardPair I t) = (if v=t then 1 else 0) := by
  dsimp only
  rw [pathProjector_eq I H,forwardPair_eq I H,backwardPair_eq I H]
  exact ⟨pairUnit_range_finrank I H t v _ _, pairUnit_range_finrank I H t v _ _,
    pairUnit_range_finrank I H t v _ _⟩

omit [Fintype S] in
/-- The two central Fourier projectors as length-three words of clocks. -/
theorem two_root_words :
    rootProjector D bicharacter 2 1 = (2:ℂ)⁻¹ • (1+s[0]*s[2]*s[4]) ∧
      rootProjector D bicharacter 2 g = (2:ℂ)⁻¹ • (1-s[0]*s[2]*s[4]) := by
  have card := groupCard
  have univ : (Finset.univ : Finset C₂) = {1,g} := by
    ext x; simpa using ComplexOrderTwo.cases_eq x
  have h₁ : bicharacter.value g 1 = 1 := by simp [TYBicharacter.value]
  simp [rootProjector, prefixProduct,card,univ,Ne.symm g_ne_one,sub_eq_add_neg,h₁]


end
end TYSemigroups.Diagram.SixStrandPauli
