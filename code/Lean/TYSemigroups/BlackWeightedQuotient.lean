import TYSemigroups.BlackEvaluationWeights
import TYSemigroups.BlackPresentationComb
import Mathlib.LinearAlgebra.Quotient.Basic
/-! # The original ω-weighted linear presentation, §§2C–D

The relations are generated in the free space on raw multiplication paths.
Evaluation descends by the cocycle identity, and reweighting each path by the
inverse of its evaluated scalar gives an explicit inverse. -/
namespace TYSemigroups.BlackPresentation.Weighted
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)
abbrev RawSpace (U V : Word S) := Walk U V →₀ k

def relations (U V : Word S) : Submodule k (RawSpace (k := k) U V) :=
  Submodule.span k {v | ∃ (p q : Walk U V) (z : kˣ), Move ω p q z ∧
    v = Finsupp.single p 1 - (z : k) • Finsupp.single q 1}

abbrev Hom (U V : Word S) := RawSpace (k := k) U V ⧸ relations ω U V

def diagram {U V : Word S} (p : Walk U V) : Hom ω U V := (relations ω U V).mkQ (Finsupp.single p 1)

theorem move_eq {U V : Word S} {p q : Walk U V} {z : kˣ} (h : Move ω p q z) :
    diagram ω p = (z : k) • diagram ω q := by
  apply sub_eq_zero.mp
  change (relations ω U V).mkQ _ - (z : k) • (relations ω U V).mkQ _ = _
  rw [← map_smul, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span ⟨p,q,z,h,rfl⟩

private def rawMap (U V : Word S) : RawSpace (k := k) U V →ₗ[k] (Route U V →₀ k) :=
  Finsupp.linearCombination k (fun p => Finsupp.single (Route.ofWalk p) ((weight ω none p : kˣ) : k))

include hω in
private theorem raw_kills (U V : Word S) : relations ω U V ≤ LinearMap.ker (rawMap ω U V) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,z,h,rfl⟩
  change rawMap ω U V _ = 0
  rw [map_sub, map_smul]
  simp only [rawMap, Finsupp.linearCombination_single, one_smul]
  have eq : Route.ofWalk p = Route.ofWalk q := Quotient.sound h.forget
  rw [eq, h.sound hω none]
  simp [Finsupp.smul_single]

def coordinates (U V : Word S) : Hom ω U V →ₗ[k] (Route U V →₀ k) :=
  (relations ω U V).liftQ (rawMap ω U V) (raw_kills ω hω U V)

@[simp] theorem coordinates_diagram {U V : Word S} (p : Walk U V) :
    coordinates ω hω U V (diagram ω p) = Finsupp.single (Route.ofWalk p) ((weight ω none p : kˣ) : k) := by
  simp [coordinates,diagram,rawMap]

private def unweight {U V : Word S} (p : Walk U V) : Hom ω U V :=
  (↑((weight ω none p)⁻¹) : k) • diagram ω p

private def readRoute (U V : Word S) : Route U V → Hom ω U V :=
  Quotient.lift (unweight ω) (by
    intro p q h
    obtain ⟨z,hz⟩ := decorate ω h
    simp only [unweight, move_eq ω hz, hz.sound hω none, smul_smul, mul_inv_rev, Units.val_mul]
    simp [mul_assoc])

private def inverseMap (U V : Word S) : (Route U V →₀ k) →ₗ[k] Hom ω U V :=
  Finsupp.linearCombination k (readRoute ω hω U V)

@[simp] private theorem inverse_coordinate {U V : Word S} (p : Walk U V) :
    inverseMap ω hω U V (coordinates ω hω U V (diagram ω p)) = diagram ω p := by
  rw [coordinates_diagram, inverseMap, Finsupp.linearCombination_single]
  change (_ : k) • ((↑((weight ω none p)⁻¹) : k) • diagram ω p) = _
  simp [smul_smul]

/-- Removing the local weights gives a linear equivalence; neither a
one-dimensional Hom nor independence of the comb has been imposed. -/
def homEquivRoutes (U V : Word S) : Hom ω U V ≃ₗ[k] (Route U V →₀ k) :=
  LinearEquiv.ofLinear (coordinates ω hω U V) (inverseMap ω hω U V)
    (by
      apply Finsupp.lhom_ext'
      intro p
      refine Quotient.inductionOn p ?_
      intro w
      apply LinearMap.ext_ring
      change coordinates ω hω U V (inverseMap ω hω U V (Finsupp.single (Route.ofWalk w) 1)) =
        Finsupp.single (Route.ofWalk w) 1
      simp only [inverseMap,Finsupp.linearCombination_single,one_smul]
      change coordinates ω hω U V ((↑((weight ω none w)⁻¹) : k) • diagram ω w) = _
      simp [Finsupp.smul_single])
    (by
      apply LinearMap.ext
      intro x
      refine Submodule.Quotient.induction_on _ x ?_
      intro f
      change ((inverseMap ω hω U V).comp ((coordinates ω hω U V).comp (relations ω U V).mkQ)) f =
        (relations ω U V).mkQ f
      suffices h : (inverseMap ω hω U V).comp ((coordinates ω hω U V).comp (relations ω U V).mkQ) =
          (relations ω U V).mkQ by rw [h]
      apply Finsupp.lhom_ext'
      intro p
      apply LinearMap.ext_ring
      exact inverse_coordinate ω hω p)

@[simp] theorem homEquivRoutes_diagram {U V : Word S} (p : Walk U V) :
    homEquivRoutes ω hω U V (diagram ω p) = Finsupp.single (Route.ofWalk p) ((weight ω none p : kˣ) : k) :=
  coordinates_diagram ω hω p

include hω in
/-- All parallel raw diagrams differ by the unique ratio of their evaluations. -/
theorem diagram_eq_ratio {U V : Word S} (p q : Walk U V) :
    diagram ω p = ((weight ω none p / weight ω none q : kˣ) : k) • diagram ω q := by
  apply move_eq
  apply (move_iff ω hω).mpr
  exact ⟨Quotient.exact (Subsingleton.elim (Route.ofWalk p) (Route.ofWalk q)), by simp⟩

include hω in
theorem diagram_ne_zero {U V : Word S} (p : Walk U V) : diagram ω p ≠ 0 := by
  intro hz
  have h := coordinates_diagram ω hω p
  rw [hz,map_zero] at h
  exact (weight ω none p).ne_zero (Finsupp.single_eq_zero.mp h.symm)
end
end TYSemigroups.BlackPresentation.Weighted
