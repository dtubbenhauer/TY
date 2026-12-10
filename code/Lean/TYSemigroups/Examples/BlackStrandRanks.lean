import TYSemigroups.Examples.BlackStrandRankBound

/-! Ten independent diagrams in the three-strand algebra obtained from
the first six-element ambient monoid. -/
namespace TYSemigroups.Examples.BlackStrandAccess
open ComplexOrderTwo Diagram Diagram.Braiding Diagram.BlackStrand Diagram.RedSites

local notation "J" => ideal false
local notation "D" => globalRelations J dot (1/2 : ℂ)
local notation "c" => braiding false parameters
private noncomputable abbrev carrier := accessible false parameters 3 (by decide)
local notation "C" => carrier
local notation "U" => u D dot 1
private abbrev p : A := (g,1)
private abbrev q : A := (1,g)
private noncomputable def W (v : A × A) : B D 1 := U 0 v.1 * U 1 v.2

private theorem crosses (j : Fin 2) : place D 1 j (redCrossing J dot c) ∈ C :=
  Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)

private theorem extracted : parametersOfDiagram J dot normalization c = parameters :=
  extracted_parameters false parameters

private theorem diag_mem (j : Fin 2) : U j diag ∈ C := by
  let z : ℂ := parameters.β
  have h := (C).pow_mem (crosses j) 2
  rw [placedRedCrossing_sq_eq_clock J dot normalization c 1 j diag dot_diag, extracted] at h
  have scaled := (C).smul_mem h (z^2)⁻¹
  change (z^2)⁻¹ • (z^2 • U j diag) ∈ C at scaled
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (show z ≠ 0 from parameters.β.ne_zero)), one_smul] using scaled

private theorem sum_mem (j : Fin 2) : U j p + U j q ∈ C := by
  classical
  let z : ℂ := (parameters.β : ℂ) / parameters.toRefinement.gauss
  have hz : z ≠ 0 := div_ne_zero parameters.β.ne_zero (parameters.toRefinement.gauss_ne_zero normalization)
  have hb := crosses j
  rw [ClockSymmetry.placed_crossing_fourier J dot normalization c 1 j, extracted] at hb
  have hw := (C).smul_mem hb z⁻¹
  change z⁻¹ • (z • _) ∈ C at hw
  rw [smul_smul, inv_mul_cancel₀ hz, one_smul] at hw
  have huniv : (Finset.univ : Finset A) = {1,diag,p,q} := by decide
  rw [huniv] at hw
  have hq : parameters.q q = parameters.q p := parameters_q_swap p
  simp only [Finset.sum_insert (by decide : (1:A) ∉ ({diag,p,q} : Finset A)),
    Finset.sum_insert (by decide : diag ∉ ({p,q} : Finset A)),
    Finset.sum_insert (by decide : p ∉ ({q} : Finset A)), Finset.sum_singleton, hq] at hw
  have hu : (parameters.q 1 : ℂ) • U j 1 ∈ C := by
    rw [u_one]; exact (C).smul_mem (C).one_mem _
  have hd := (C).smul_mem (diag_mem j) (parameters.q diag : ℂ)
  have hmix : (parameters.q p : ℂ) • (U j p + U j q) ∈ C := by
    convert ((C).sub_mem ((C).sub_mem hw hu) hd) using 1
    rw [smul_add]
    abel
  have res := (C).smul_mem hmix (parameters.q p : ℂ)⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ (parameters.q p).ne_zero, one_smul] using res

private theorem signs :
    dot.value p p = -1 ∧ dot.value q q = -1 ∧ dot.value p q = 1 ∧ dot.value q p = 1 := by
  have hr (a : C₂) : bicharacter.value a 1 = 1 :=
    (bicharacter.value_symm _ _).trans (bicharacter.value_one_left _)
  change bicharacter.value g g * bicharacter.value 1 1 = -1 ∧
    bicharacter.value 1 1 * bicharacter.value g g = -1 ∧
    bicharacter.value g 1 * bicharacter.value 1 g = 1 ∧
    bicharacter.value 1 g * bicharacter.value g 1 = 1
  simp [hr]

private theorem split_mem :
    W (p,p) + W (q,q) ∈ C ∧ W (p,q) + W (q,p) ∈ C := by
  let E := W (p,p) + W (q,q)
  let F := W (p,q) + W (q,p)
  have rev (a b : A) : U 1 b * U 0 a = dot.value a b • W (a,b) := by
    change _ = _ • (U 0 a * U 1 b)
    rw [u_adjacent J dot normalization 1 0 1 (by decide), smul_smul,
      mul_inv_cancel₀ (show dot.value a b ≠ 0 from (dot.pairing a b).ne_zero), one_smul]
  have he : E+F ∈ C := by
    convert ((C).mul_mem (sum_mem 0) (sum_mem 1)) using 1
    simp only [E,F,W,add_mul,mul_add]
    abel
  have hf : -E+F ∈ C := by
    convert ((C).mul_mem (sum_mem 1) (sum_mem 0)) using 1
    simp only [add_mul, mul_add, rev, signs.1, signs.2.1, signs.2.2.1, signs.2.2.2,
      neg_one_smul, one_smul, E, F]
    abel
  have twiceE : (2 : ℂ) • E ∈ C := by convert ((C).sub_mem he hf) using 1; rw [two_smul]; abel
  have twiceF : (2 : ℂ) • F ∈ C := by convert ((C).add_mem he hf) using 1; rw [two_smul]; abel
  have half (x : B D 1) (hx : (2 : ℂ) • x ∈ C) : x ∈ C := by
    have h := (C).smul_mem hx (2 : ℂ)⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using h
  exact ⟨half E twiceE, half F twiceF⟩

private def rows : Fin 10 → List (A × A) :=
  ![[(1,1)],[(1,diag)],[(diag,1)],[(diag,diag)],[(1,p),(1,q)],[(diag,p),(diag,q)],
    [(p,1),(q,1)],[(p,diag),(q,diag)],[(p,p),(q,q)],[(p,q),(q,p)]]

private def representative : Fin 10 → A × A :=
  ![(1,1),(1,diag),(diag,1),(diag,diag),(1,p),(diag,p),(p,1),(p,diag),(p,p),(p,q)]

private def rowCounts : ∀ i j, (rows j).count (representative i) = if i=j then 1 else 0 := by decide

set_option maxHeartbeats 1400000 in
private theorem rows_mem (i : Fin 10) : ((rows i).map W).sum ∈ C := by
  have one (j : Fin 2) : U j 1 ∈ C := by rw [u_one]; exact (C).one_mem
  fin_cases i
  · change U 0 1 * U 1 1 + 0 ∈ C
    simpa only [add_zero] using (C).mul_mem (one 0) (one 1)
  · change U 0 1 * U 1 diag + 0 ∈ C
    simpa only [add_zero] using (C).mul_mem (one 0) (diag_mem 1)
  · change U 0 diag * U 1 1 + 0 ∈ C
    simpa only [add_zero] using (C).mul_mem (diag_mem 0) (one 1)
  · change U 0 diag * U 1 diag + 0 ∈ C
    simpa only [add_zero] using (C).mul_mem (diag_mem 0) (diag_mem 1)
  · change U 0 1 * U 1 p + (U 0 1 * U 1 q + 0) ∈ C
    simpa only [add_zero, add_mul, mul_add, W] using (C).mul_mem (one 0) (sum_mem 1)
  · change U 0 diag * U 1 p + (U 0 diag * U 1 q + 0) ∈ C
    simpa only [add_zero, add_mul, mul_add, W] using (C).mul_mem (diag_mem 0) (sum_mem 1)
  · change U 0 p * U 1 1 + (U 0 q * U 1 1 + 0) ∈ C
    simpa only [add_zero, add_mul, mul_add, W] using (C).mul_mem (sum_mem 0) (one 1)
  · change U 0 p * U 1 diag + (U 0 q * U 1 diag + 0) ∈ C
    simpa only [add_zero, add_mul, mul_add, W] using (C).mul_mem (sum_mem 0) (diag_mem 1)
  · change U 0 p * U 1 p + (U 0 q * U 1 q + 0) ∈ C
    simpa only [add_zero, add_mul, mul_add, W] using split_mem.1
  · change U 0 p * U 1 q + (U 0 q * U 1 p + 0) ∈ C
    simpa only [add_zero, add_mul, mul_add, W] using split_mem.2

private def idx (v : A × A) : Fin 2 → A := ![v.1,v.2]
private theorem idx_inj : Function.Injective idx := by
  intro v w e
  exact Prod.ext (congrFun e 0) (congrFun e 1)

private noncomputable def readRow (i : Fin 10) : B D 1 →ₗ[ℂ] ℂ :=
  (orderedBasis J dot normalization 1).coord (idx (representative i))

private theorem read_word (i : Fin 10) (v : A × A) :
    readRow i (W v) = if representative i = v then 1 else 0 := by
  classical
  have hw : W v = orderedBasis J dot normalization 1 (idx v) := by
    simp [W, orderedBasis_apply, List.ofFn_succ, idx]
  rw [hw,readRow,Basis.coord_apply,Basis.repr_self]
  change (Finsupp.single (idx v) (1 : ℂ)) (idx (representative i)) = _
  simp only [Finsupp.single_apply, idx_inj.eq_iff]
  by_cases h : representative i = v
  · simp only [h, if_true]
  · simp only [if_neg h, if_neg (Ne.symm h)]

private theorem read_sum (i : Fin 10) (l : List (A × A)) :
    readRow i (l.map W).sum = (l.count (representative i) : ℂ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,map_add,read_word,ih,List.count_cons]
    by_cases h : representative i = x
    · subst x; simp [add_comm]
    · simp [h,Ne.symm h,beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem independent_of_coordinates {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : Fin 10 → M) (rd : Fin 10 → M →ₗ[ℂ] ℂ)
    (hv : ∀ i j, rd i (v j) = if i=j then 1 else 0) : LinearIndependent ℂ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have h := congrArg (rd i) hf
  change rd i (∑ j, f j • v j) = rd i 0 at h
  rw [map_sum, map_zero] at h
  simpa [map_smul, hv] using h

/-- One of the ten disjoint orbit sums of the actual ordered Fourier diagrams. -/
noncomputable def orbitSum (j : Fin 10) : accessible false parameters 3 (by decide) :=
  ⟨_, rows_mem j⟩

private theorem orbitSum_independent : LinearIndependent ℂ orbitSum := by
  apply independent_of_coordinates orbitSum
    (fun i => (readRow i).comp (C).toSubmodule.subtype)
  intro i j
  change readRow i ((rows j).map W).sum = _
  rw [read_sum,rowCounts]
  split <;> norm_num

/-- Ten disjoint sums of ordered diagram basis vectors lie in the accessible algebra. -/
theorem ten_le_finrank : 10 ≤ Module.finrank ℂ (accessible false parameters 3 (by decide)) := by
  letI := Module.Finite.of_basis (orderedBasis J dot normalization 1)
  letI : Module.Finite ℂ C := Module.Finite.of_injective
    (C).toSubmodule.subtype Subtype.val_injective
  simpa only [Fintype.card_fin] using orbitSum_independent.fintype_card_le_finrank

/-- The accessible diagram algebra has dimension ten for the first ambient monoid. -/
theorem accessible_false_three_finrank :
    Module.finrank ℂ (accessible false parameters 3 (by decide)) = 10 :=
  le_antisymm first_three_dimension_le ten_le_finrank

/-- The ten disjoint orbit sums form a basis of the actual accessible algebra. -/
noncomputable def accessibleOrbitBasis :
    Basis (Fin 10) ℂ (accessible false parameters 3 (by decide)) :=
  basisOfLinearIndependentOfCardEqFinrank orbitSum_independent
    (by rw [Fintype.card_fin, accessible_false_three_finrank])

@[simp] theorem accessibleOrbitBasis_apply (j : Fin 10) : accessibleOrbitBasis j = orbitSum j :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j

/-- The two six-element examples give distinct dimensions inside their three-strand algebras. -/
theorem three_strand_dimensions :
    Module.finrank ℂ (accessible false parameters 3 (by decide)) = 10 ∧
    Module.finrank ℂ (accessible true parameters 3 (by decide)) = 16 :=
  ⟨accessible_false_three_finrank, accessible_true_three_finrank⟩

end TYSemigroups.Examples.BlackStrandAccess
