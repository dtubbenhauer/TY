import TYSemigroups.BlackGaugeClassification
import TYSemigroups.BlackGradedCrossingSums
import TYSemigroups.BraidingTransport

/-! # Twisted black crossings (Proposition 2F.8)

Classify all natural invertible crossings of the graded category. The
semigroup need not have an identity. The symmetry test uses the composite
of the two actual crossings on arbitrary finite sums. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Crossings
open Semigroupal
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)
local notation "P" => Line.semigroupal ω hω

/-- Both equations of (2F.9), in the order printed in v1. -/
@[ext] structure Data where
  b : S → S → kˣ
  comm : ∀ r s : S, r*s = s*r
  first : ∀ r s t, b r (s*t) = b r s * b r t * ω s r t / (ω r s t * ω s t r)
  second : ∀ r s t, b (r*s) t = b r t * b s t * ω r s t * ω t r s / ω r t s

def lineCoefficient (c : (P).Braiding) (a b : S) : kˣ := Gauge.isoScalar (c.app ⟨a⟩ ⟨b⟩)

def read (c : (P).Braiding) : Data ω where
  b := lineCoefficient ω hω c
  comm r s := Gauge.degree_eq_of_iso (c.app ⟨r⟩ ⟨s⟩)
  first r s t := by
    let b := lineCoefficient ω hω c
    have h := congrArg Subtype.val (c.hexagon ⟨r⟩ ⟨s⟩ ⟨t⟩)
    change (ω r s t : k) * ((b r (s*t) : k) * (ω s t r : k)) =
      ((b r s : k) * 1) * ((ω s r t : k) * (1 * (b r t : k))) at h
    apply Units.ext
    change (b r (s*t) : k) = _
    simp only [Units.val_div_eq_div_val, Units.val_mul]
    field_simp
    linear_combination h
  second r s t := by
    let b := lineCoefficient ω hω c
    have h := congrArg Subtype.val ((c.toCrossing.reverse_hexagon_iff).mp c.reverse_hexagon ⟨r⟩ ⟨s⟩ ⟨t⟩)
    change (↑((ω r s t)⁻¹) : k) * ((b (r*s) t : k) * ↑((ω t r s)⁻¹)) =
      (1 * (b s t : k)) * ((↑((ω r t s)⁻¹) : k) * ((b r t : k) * 1)) at h
    apply Units.ext
    change (b (r*s) t : k) = _
    simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_inv_eq_inv_val] at h ⊢
    field_simp at h ⊢
    linear_combination h

def ofData (D : Data ω) : (P).Braiding where
  app X Y := Line.unitIso (D.comm _ _) (D.b X.degree Y.degree)
  natural {X Y X' Y'} f g := by
    apply Subtype.ext
    change (f.val*g.val)*(D.b X'.degree Y'.degree : k) = (D.b X.degree Y.degree : k)*(g.val*f.val)
    by_cases hx : X.degree = X'.degree
    · by_cases hy : Y.degree = Y'.degree
      · rw [congrArg₂ D.b hx hy]; ac_rfl
      · simp [g.property hy]
    · simp [f.property hx]
  hexagon X Y Z := by
    apply Subtype.ext
    let a := X.degree; let b := Y.degree; let c := Z.degree
    change (ω a b c : k) * ((D.b a (b*c) : k) * (ω b c a : k)) =
      ((D.b a b : k) * 1) * ((ω b a c : k) * (1 * (D.b a c : k)))
    rw [D.first]
    simp only [Units.val_mul, Units.val_div_eq_div_val]
    field_simp
    ring
  reverse_hexagon X Y Z := by
    apply Subtype.ext
    let a := X.degree; let b := Y.degree; let c := Z.degree
    change (ω a b c : k) * ((↑((D.b (b*c) a)⁻¹) : k) * (ω b c a : k)) =
      ((↑((D.b b a)⁻¹) : k) * 1) * ((ω b a c : k) * (1 * (↑((D.b c a)⁻¹) : k)))
    rw [D.second]
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    field_simp
    ring

def lineEquiv : (P).Braiding ≃ Data ω where
  toFun := read ω hω
  invFun := ofData ω hω
  left_inv c := by
    apply Braiding.ext; funext X Y; apply Iso.ext; apply Subtype.ext; rfl
  right_inv d := by apply Data.ext; rfl

/-- All braidings of finite graded spaces. Extraction uses naturality on every
summand inclusion. The inverse is the scalar-weighted flip on each summand. -/
def gradedBraidingEquiv : (BlackGraded.semigroupal ω hω).Braiding ≃ Data ω :=
  (braidingOnSumsEquiv (Line.tensor_biadditive ω hω)).symm.trans (lineEquiv ω hω)

section Unit
variable {M : Type*} [Monoid M] {η : M → M → M → kˣ}
theorem at_unit (D : Data η) (hn : BlackCocycle.Normalized η) (s : M) :
    D.b 1 s = 1 ∧ D.b s 1 = 1 := by
  have l := D.second 1 1 s
  have r := D.first s 1 1
  simp only [one_mul, mul_one, hn.1, hn.2.1, hn.2.2, div_one] at l r
  exact ⟨mul_left_cancel (show D.b 1 s * D.b 1 s = D.b 1 s * 1 by simpa using l.symm),
    mul_left_cancel (show D.b s 1 * D.b s 1 = D.b s 1 * 1 by simpa using r.symm)⟩
end Unit

private theorem symmetric_iff_reverse {C : Type*} [Category C] {T : Semigroupal C} (c : T.Crossing) :
    (∀ X Y, (c.app X Y).hom ≫ (c.app Y X).hom = 𝟙 _) ↔ c = c.reverse := by
  constructor
  · intro h
    apply Crossing.ext; funext X Y; apply Iso.ext
    apply (cancel_mono (c.app Y X).hom).mp
    simpa [Crossing.reverse] using h X Y
  · intro h X Y
    have h' := congrArg (fun f : T.Crossing => (f.app X Y).hom) h
    dsimp only at h'
    rw [h']; exact (c.app Y X).inv_hom_id

/-- The double crossing is the identity on every pair of graded spaces
exactly when the two homogeneous coefficients are reciprocal. -/
theorem graded_symmetric_iff (c : (BlackGraded.semigroupal ω hω).Braiding) :
    (∀ X Y, (c.app X Y).hom ≫ (c.app Y X).hom = 𝟙 _) ↔
      ∀ r s, (gradedBraidingEquiv ω hω c).b r s * (gradedBraidingEquiv ω hω c).b s r = 1 := by
  let H := Line.tensor_biadditive ω hω
  let d := c.toCrossing.onEntries H
  have hd : d.onSums H = c.toCrossing := Crossing.onSums_entries H c.toCrossing
  have test : c.toCrossing = c.toCrossing.reverse ↔ d = d.reverse := by
    rw [← hd, Crossing.onSums_reverse]
    constructor
    · intro eq
      simpa only [Crossing.entries_onSums] using congrArg (Crossing.onEntries H) eq
    · exact congrArg (Crossing.onSums H)
  rw [symmetric_iff_reverse c.toCrossing, test, ← symmetric_iff_reverse d]
  constructor
  · intro h r s
    exact Units.ext (congrArg Subtype.val (h ⟨r⟩ ⟨s⟩))
  · intro h X Y
    exact Subtype.ext (congrArg Units.val (h X.degree Y.degree))

/-- The homogeneous entry of the actual crossing on arbitrary finite sums. -/
theorem homogeneous_entry (c : (BlackGraded.semigroupal ω hω).Braiding)
    (M N : Space S k) (i : M.ι) (j : N.ι) :
    ((c.app M N).hom (i,j) (j,i)).val = ((gradedBraidingEquiv ω hω c).b (M.X i).degree (N.X j).degree : k) := by
  let H := Line.tensor_biadditive ω hω
  have h := congrArg (fun d : (BlackGraded.semigroupal ω hω).Crossing =>
    ((d.app M N).hom (i,j) (j,i)).val) (Crossing.onSums_entries H c.toCrossing)
  dsimp only at h
  rw [← h]
  change (Diagram.permuteMap (M := MatTensor.obj (P) M N) (N := MatTensor.obj (P) N M)
    (Equiv.prodComm _ _) _ (i,j) (j,i)).val = _
  simp only [Diagram.permuteMap, dif_pos (rfl : (Equiv.prodComm M.ι N.ι) (i,j) = (j,i)),
    eqToHom_refl, Category.comp_id]
  split_ifs with he
  · rfl
  · exact (he rfl).elim

end
end TYSemigroups.BlackGraded.Crossings
