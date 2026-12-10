import TYSemigroups.Examples.BlackStrandAccess
import TYSemigroups.ClockMembership
import Mathlib.Data.Fin.VecNotation

/-! On three red strands the component swap of the Klein four ideal permutes
the sixteen ordered Fourier diagrams. Every diagram generated in the first
ambient monoid is fixed, so its coefficients are determined by ten orbits. -/
namespace TYSemigroups.Examples.BlackStrandAccess
open ComplexOrderTwo Diagram Diagram.Braiding Diagram.RedSites Diagram.BlackStrand

private def axisSwap : A ≃* A := MulEquiv.prodComm

private theorem axisSwap_form (x y : A) : dot.value (axisSwap x) (axisSwap y) = dot.value x y :=
  mul_comm (bicharacter.value x.2 y.2) (bicharacter.value x.1 y.1)

private def swapTuple (v : Fin 2 → A) : Fin 2 → A := fun i => axisSwap (v i)

private def orbitRep (i : Fin 10) : Fin 2 → A :=
  let p : A := (1,g)
  let r : A := (g,1)
  let z : A × A := ![(1,1),(1,p),(1,diag),(p,1),(p,p),(p,r),(p,diag),(diag,1),(diag,p),(diag,diag)] i
  ![z.1,z.2]

set_option maxRecDepth 5000 in
private theorem orbit_coverage : ∀ v : Fin 2 → A, ∃ i,
    orbitRep i = v ∨ orbitRep i = swapTuple v := by decide

local notation "C" => accessible false parameters 3 (by decide)
local notation "I₀" => ideal false
local notation "D" => globalRelations (ideal false) dot (1/2 : ℂ)
local notation "c₀" => braiding false parameters
local notation "b₀" => orderedBasis (ideal false) dot normalization 1
local notation "α" => ClockSymmetry.action (ideal false) dot normalization parameters axisSwap axisSwap_form 1

private theorem extracted : parametersOfDiagram I₀ dot normalization c₀ = parameters :=
  extracted_parameters false parameters

private theorem basis_swap (v : Fin 2 → A) : α (b₀ v) = b₀ (swapTuple v) := by
  rw [isometry_orderedBasis]
  have h (j : Fin 2) : (parameters.q (axisSwap (v j)) : ℂ) / (parameters.q (v j) : ℂ) = 1 := by
    change (parameters.q (v j).swap : ℂ) / (parameters.q (v j) : ℂ) = 1
    rw [parameters_q_swap, div_self (parameters.q (v j)).ne_zero]
  simp only [h, List.ofFn_const, List.prod_replicate, one_pow, one_smul]
  rfl

private theorem accessible_fixed (f : C) : α f.val = f.val := by
  have hX (s : Ambient false) (hs : s ∈ outside false) : axisSwap ((I₀).retraction s) = (I₀).retraction s := by
    rcases outside_cases hs with rfl | rfl
    · rw [(I₀).retraction_one, map_one]
    · rw [retract_extra]; rfl
  have h := firstSiteBraidAlgebra_le_equalizer I₀ dot normalization c₀ (outside false)
    axisSwap axisSwap_form hX 1
  have hf := f.property
  change f.val ∈ firstSitePositiveAlgebra I₀ dot normalization c₀ (outside false) 1 at hf
  rw [firstSitePositiveAlgebra_eq] at hf
  have hh := h hf
  change ClockSymmetry.action I₀ dot normalization (parametersOfDiagram I₀ dot normalization c₀)
    axisSwap axisSwap_form 1 f.val = f.val at hh
  rwa [extracted] at hh

private theorem coordinate_swap (f : C) (v : Fin 2 → A) :
    (b₀).coord (swapTuple v) f.val = (b₀).coord v f.val := by
  classical
  have law : ((b₀).coord (swapTuple v)).comp (α).toLinearMap = (b₀).coord v := by
    apply (b₀).ext
    intro j
    rw [LinearMap.comp_apply]
    change (b₀).coord (swapTuple v) (α (b₀ j)) = (b₀).coord v (b₀ j)
    rw [basis_swap]
    by_cases eq : j = v
    · subst j; simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
    · have ne : swapTuple j ≠ swapTuple v :=
        fun h => eq (funext fun i => axisSwap.injective (congrFun h i))
      simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ne, Ne.symm ne, eq, Ne.symm eq, if_false]
  have h := DFunLike.congr_fun law f.val
  change (b₀).coord (swapTuple v) (α f.val) = _ at h
  rwa [accessible_fixed] at h

/-- Ten Fourier coordinates suffice to determine every accessible operator on m³
in the six-element ambient monoid with h²=e. -/
theorem first_three_dimension_le :
    Module.finrank ℂ (accessible false parameters 3 (by decide)) ≤ 10 := by
  let restrict : C →ₗ[ℂ] (Fin 10 → ℂ) :=
    LinearMap.pi fun i => ((b₀).coord (orbitRep i)).comp (C).toSubmodule.subtype
  have injective : Function.Injective restrict := by
    intro f g he
    have h (i : Fin 10) : (b₀).coord (orbitRep i) f.val = (b₀).coord (orbitRep i) g.val :=
      congrFun he i
    apply Subtype.ext
    apply (b₀).repr.injective
    ext v
    change (b₀).coord v f.val = (b₀).coord v g.val
    obtain ⟨i, hi | hi⟩ := orbit_coverage v
    · simpa only [hi] using h i
    · simpa only [hi, coordinate_swap] using h i
  simpa using LinearMap.finrank_le_finrank_of_injective injective

end TYSemigroups.Examples.BlackStrandAccess
