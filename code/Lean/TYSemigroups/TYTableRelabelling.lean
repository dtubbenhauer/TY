import TYSemigroups.RecouplingRawTable
import TYSemigroups.TYDataExistence

/-! # Recovering and relabelling the eight coefficient types

Each coefficient can be read at a specified admissible boundary. In the
three-red row the first matrix index is the right intermediate channel.
-/
namespace TYSemigroups.VertexGauge.RawCoefficients
variable {A B k : Type*} [Group A] [Group B] [Field k]

theorem ext_entries (r s : RawCoefficients A k)
    (h : ∀ a b c t e j, r.entry a b c t e j = s.entry a b c t e j) : r = s := by
  have ho : r.omega = s.omega := by
    funext a b c
    apply Units.ext
    simpa [entry, scalar, admissible, mul_assoc] using
      h (some a) (some b) (some c) (some (a*b*c)) (some (a*b)) (some (b*c))
  have hu : r.u = s.u := by
    funext a b
    apply Units.ext
    simpa [entry, scalar, admissible] using h (some a) (some b) none none (some (a*b)) none
  have hv : r.v = s.v := by
    funext a b
    apply Units.ext
    simpa [entry, scalar, admissible] using h none (some a) (some b) none none (some (a*b))
  have hc : r.chi = s.chi := by
    funext a b
    apply Units.ext
    simpa [entry, scalar, admissible] using h (some a) none (some b) none none none
  have hB : r.B = s.B := by
    funext a x
    apply Units.ext
    simpa [entry, scalar, admissible] using h (some a) none none (some x) none (some (a⁻¹*x))
  have hd : r.d = s.d := by
    funext a x
    apply Units.ext
    simpa [entry, scalar, admissible] using h none (some a) none (some x) none none
  have hE : r.E = s.E := by
    funext a x
    apply Units.ext
    simpa [entry, scalar, admissible] using h none none (some a) (some x) (some (x*a⁻¹)) none
  have hT : r.T = s.T := by
    funext j e
    simpa [entry, scalar, admissible] using h none none none none (some e) (some j)
  cases r
  cases s
  congr

def relabel (r : RawCoefficients B k) (f : A ≃* B) : RawCoefficients A k where
  omega a b c := r.omega (f a) (f b) (f c)
  u a b := r.u (f a) (f b)
  v a b := r.v (f a) (f b)
  chi a b := r.chi (f a) (f b)
  B a b := r.B (f a) (f b)
  d a b := r.d (f a) (f b)
  E a b := r.E (f a) (f b)
  T j e := r.T (f j) (f e)

private theorem admissible_map (f : A ≃* B) (a b t : Option A) :
    admissible (a.map f) (b.map f) (t.map f) ↔ admissible a b t := by
  cases a <;> cases b <;> cases t <;> simp [admissible, ← map_mul]

theorem relabel_entry (r : RawCoefficients B k) (f : A ≃* B) (a b c t e j : Option A) :
    (r.relabel f).entry a b c t e j = r.entry (a.map f) (b.map f) (c.map f)
      (t.map f) (e.map f) (j.map f) := by
  classical
  have e₁ := admissible_map f a b e
  have e₂ := admissible_map f e c t
  have e₃ := admissible_map f b c j
  have e₄ := admissible_map f a j t
  unfold entry
  by_cases h : admissible a b e ∧ admissible e c t ∧ admissible b c j ∧ admissible a j t
  · rw [if_pos h, if_pos ⟨e₁.mpr h.1,e₂.mpr h.2.1,e₃.mpr h.2.2.1,e₄.mpr h.2.2.2⟩]
    cases a <;> cases b <;> cases c <;> cases t <;> cases e <;> cases j <;> rfl
  · rw [if_neg h, if_neg (fun hh => h ⟨e₁.mp hh.1, e₂.mp hh.2.1,
        e₃.mp hh.2.2.1, e₄.mp hh.2.2.2⟩)]

end TYSemigroups.VertexGauge.RawCoefficients

namespace TYSemigroups.TYBicharacter
open VertexGauge.RawCoefficients
variable {A B k : Type*} [CommGroup A] [CommGroup B] [Field k]

theorem relabel_fourier_table (χ : TYBicharacter B k) (τ : k) (f : A ≃* B) :
    (normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ)).relabel f =
    normalized (fun a b => (χ.pullbackEquiv f).pairing a b)
      (fun a b => (χ.pullbackEquiv f).pairing a b) ((χ.pullbackEquiv f).fourier τ) := by
  have hF : (fun j e => χ.fourier τ (f j) (f e)) = (χ.pullbackEquiv f).fourier τ := by
    funext j e
    simp [fourier, value, pullbackEquiv]
  unfold normalized relabel
  rw [← hF]
  rfl
end TYSemigroups.TYBicharacter
