import TYSemigroups.BraidingVertices

/-! Channel coefficients, their change of basis and inverse crossings in §8A. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D
local notation "M₀" => Mat_.embedding (Object D)

theorem crossing_contraction (c : (P).Braiding) (hc : ∀ s t : S, s*t=t*s) {x y t : Option S}
    (h : t ∈ outputs I x y) :
    compQ D (compQ D (ofRaw D (.incl x y ⟨t,h⟩)) (crossingAt I χ c x y))
      (ofRaw D (.proj y x ⟨t,swapAllowed I hc h⟩)) =
      ((diagramCoefficients I χ H c).value I x y t : k) • ofRaw D (.id (.one t)) := by
  rw [crossing_split I χ H c hc, map_smul, LinearMap.smul_apply]
  exact congrArg (_ • ·) (vertex_cancel D y x ⟨t,swapAllowed I hc h⟩)

/-- Rescale projections by z and their splitting inclusions by the reciprocal.
The outgoing and incoming vertices can be scaled independently. -/
theorem crossing_gauge (c : (P).Braiding) (hc : ∀ s t : S, s*t=t*s) {x y t : Option S}
    (h : t ∈ outputs I x y) (zin zout : kˣ) :
    compQ D (compQ D ((zin : k)⁻¹ • ofRaw D (.incl x y ⟨t,h⟩)) (crossingAt I χ c x y))
      ((zout : k) • ofRaw D (.proj y x ⟨t,swapAllowed I hc h⟩)) =
      ((zout : k) / (zin : k) * ((diagramCoefficients I χ H c).value I x y t : k)) •
        ofRaw D (.id (.one t)) := by
  simp only [map_smul, LinearMap.smul_apply, crossing_contraction I χ H c hc, smul_smul, div_eq_mul_inv]
  rw [mul_assoc]

/-- Negative crossing with input (y,x), the inverse component of precisely
the positive crossing with input (x,y). -/
noncomputable def inverseCrossingAt (c : (P).Braiding) (x y : Option S) :
    Hom D ((Word.one y).append (.one x)) ((Word.one x).append (.one y)) :=
  (c.app ((M₀).obj ⟨.one x⟩) ((M₀).obj ⟨.one y⟩)).inv (.unit,.unit) (.unit,.unit)

omit [Fintype S] in
theorem crossing_inverse_cancel (c : (P).Braiding) (x y : Option S) :
    compQ D (crossingAt I χ c x y) (inverseCrossingAt I χ c x y) =
      ofRaw D (.id ((Word.one x).append (.one y))) := by
  let f := c.app ((M₀).obj ⟨.one x⟩) ((M₀).obj ⟨.one y⟩)
  have eq := congrArg (fun g => g (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) f.hom_inv_id
  dsimp only at eq
  rw [Mat_.comp_apply, Mat_.id_apply_self] at eq
  change (∑ j : PUnit × PUnit, _) = _ at eq
  rw [Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit)] at eq
  exact eq

theorem inverse_crossing_split (c : (P).Braiding) (hc : ∀ s t : S, s*t=t*s) {x y t : Option S}
    (h : t ∈ outputs I x y) :
    compQ D (ofRaw D (.incl y x ⟨t,swapAllowed I hc h⟩)) (inverseCrossingAt I χ c x y) =
      (((diagramCoefficients I χ H c).value I x y t)⁻¹ : kˣ) • ofRaw D (.incl x y ⟨t,h⟩) := by
  let r := (diagramCoefficients I χ H c).value I x y t
  have eq := congrArg (fun f => compQ D f (inverseCrossingAt I χ c x y)) (crossing_split I χ H c hc h)
  dsimp only at eq
  rw [compQ_assoc, crossing_inverse_cancel, compQ_id_right, map_smul, LinearMap.smul_apply] at eq
  change _ = r⁻¹ • _
  rw [eq]
  exact (inv_smul_smul r _).symm

end TYSemigroups.Diagram.Braiding
