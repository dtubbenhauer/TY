import TYSemigroups.GaugeNormalization
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Defs

/-!
# Extracting the four raw scalar pentagons

This is (4B.2) with the zero convention for inadmissible vertices and a sum
over possible middle channels. Specializing its input and boundary channels
gives the hypotheses used to construct the normalizing gauges. The passage
from the categorical pentagon to its matrix-coordinate equation is upstream.
-/

namespace TYSemigroups.VertexGauge

variable {G k : Type*} [Group G] [Field k]

/-- The eight coefficient types in (4B.1). The matrix can have zero entries. -/
structure RawCoefficients (G k : Type*) [Field k] where
  omega : G → G → G → kˣ
  u : G → G → kˣ
  v : G → G → kˣ
  chi : G → G → kˣ
  B : G → G → kˣ
  d : G → G → kˣ
  E : G → G → kˣ
  T : G → G → k

namespace RawCoefficients

/-- The eight coefficient types in the normal basis (4B.5). -/
def normalized (χ d : G → G → kˣ) (T : Matrix G G k) : RawCoefficients G k where
  omega := fun _ _ _ => 1
  u := fun _ _ => 1
  v := fun _ _ => 1
  B := fun _ _ => 1
  E := fun _ _ => 1
  chi := χ
  d := d
  T := T

/-- Admissible trivalent vertices of the local TY group rule. -/
def admissible : Option G → Option G → Option G → Prop
  | some a, some b, c => some (a * b) = c
  | some _, none, c => c = none
  | none, some _, c => c = none
  | none, none, c => c.isSome

variable (R : RawCoefficients G k)

/-- The scalar attached to a triple before inserting zero at inadmissible
indices. For the three-red triple the column is `e` and row is `f`. -/
def scalar : Option G → Option G → Option G → Option G → Option G → Option G → k
  | some a, some b, some c, _, _, _ => R.omega a b c
  | some a, some b, none, _, _, _ => R.u a b
  | none, some a, some b, _, _, _ => R.v a b
  | some a, none, some b, _, _, _ => R.chi a b
  | some a, none, none, some x, _, _ => R.B a x
  | none, some a, none, some x, _, _ => R.d a x
  | none, none, some a, some x, _, _ => R.E a x
  | none, none, none, none, some x, some y => R.T y x
  | _, _, _, _, _, _ => 0

/-- Matrix entry `F^(rst;out)_(f,e)` with inadmissible indices set to zero. -/
noncomputable def entry (r s t out e f : Option G) : k := by
  classical
  exact if admissible r s e ∧ admissible e t out ∧ admissible s t f ∧ admissible r f out
    then R.scalar r s t out e f else 0

variable [Fintype G]

/-- Sum over the outputs of `s ⊗ t`. Only red-red fusion requires a sum. -/
def sumMiddle : Option G → Option G → (Option G → k) → k
  | some a, some b, φ => φ (some (a * b))
  | none, none, φ => ∑ h : G, φ (some h)
  | _, _, φ => φ none

/-- The component pentagon (4B.2) before choosing a normal basis. -/
def ComponentPentagon : Prop :=
  ∀ r s t w e f k' l out : Option G,
    sumMiddle s t (fun h => R.entry s t w l h k' * R.entry r h w out f l *
      R.entry r s t f e h) = R.entry r s k' out e l * R.entry e t w out f k'

/-- Unit components of the chosen strict unit vertices used in the
normalization proof. They do not follow from the pentagon alone. -/
structure UnitRows : Prop where
  omega_left (a b : G) : R.omega 1 a b = 1
  omega_middle (a b : G) : R.omega a 1 b = 1
  omega_right (a b : G) : R.omega a b 1 = 1
  u_left (a : G) : R.u 1 a = 1
  u_right (a : G) : R.u a 1 = 1
  B_unit : R.B 1 1 = 1
  E_unit : R.E 1 1 = 1

/-- Four explicit evaluations of the uniform cubic-quadratic relation.
For input `(a,m,m,c)` the intermediate channel ranges over all of `G`, but
admissibility and cancellation leave exactly the summand indexed by `b`. -/
theorem rawRows (h : R.ComponentPentagon) (un : R.UnitRows) :
    RawNormalizationRows R.omega R.u R.v R.B R.E := by
  classical
  refine ⟨?_, ?_, ?_, ?_, un.omega_left, un.omega_middle, un.omega_right, un.u_left,
    un.u_right, un.B_unit, un.E_unit⟩
  · intro a b c
    apply Units.ext
    have H := h (some a) (some b) (some c) none (some (a * b)) (some (a * b * c))
      none none none
    simpa [sumMiddle, entry, admissible, scalar, mul_assoc, mul_comm, mul_left_comm] using H
  · intro a b c
    apply Units.ext
    have H := h (some a) (some b) none none (some (a * b)) none
      (some c) (some (b * c)) (some (a * b * c))
    simpa [sumMiddle, entry, admissible, scalar, mul_assoc] using H
  · intro a b c
    apply Units.ext
    have H := h (some a) none none (some c) none (some (a * b))
      none (some (b * c)) (some (a * b * c))
    simpa [sumMiddle, entry, admissible, scalar, mul_assoc] using H
  · intro a b c
    apply Units.ext
    have H := h none none (some b) (some c) (some a) (some (a * b))
      (some (b * c)) none (some (a * (b * c)))
    simpa [sumMiddle, entry, admissible, scalar, mul_assoc] using H

/-- From the unnormalized component equation to the five simultaneous
unit coefficients in (4B.5), with the vertex scalars exhibited. -/
theorem normalize (h : R.ComponentPentagon) (un : R.UnitRows) :
    Normalizes R.omega R.u R.v R.B R.E R.u (fun x => R.B x x)
      (fun a => (R.E a a * R.B a a)⁻¹) :=
  (R.rawRows h un).normalizingGauge

end RawCoefficients
end TYSemigroups.VertexGauge
