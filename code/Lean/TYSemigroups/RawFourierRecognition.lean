import TYSemigroups.PentagonFromRows

/-! Consequences of the normalized categorical coefficient table. The four-red
row at the identity gives the field-order obstruction before installing a
commutative group structure on the original indexing group. -/
namespace TYSemigroups.VertexGauge.RawCoefficients
noncomputable section
variable {G k : Type*} [Group G] [Fintype G] [DecidableEq G] [Field k]
open VertexGauge

/-- A property of a specified coefficient table, retaining the values of every
entry, the multiplicative and separation laws, and the categorical scale T₁,₁. -/
structure FourierForm (r : RawCoefficients G k) : Prop where
  normal : r = normalized r.chi r.d r.T
  multiplicative_left (a b c : G) : r.chi (a*b) c = r.chi a c * r.chi b c
  multiplicative_right (a b c : G) : r.chi a (b*c) = r.chi a b * r.chi a c
  symmetric (a b : G) : r.chi a b = r.chi b a
  separate {a b : G} : (∀ y, r.chi a y = r.chi b y) → a = b
  mixed (a b : G) : r.d a b = r.chi a b
  matrix_entry (y x : G) : r.T y x = r.T 1 1 * (r.chi x y : k)⁻¹
  commutes (a b : G) : a*b = b*a
  normalization : (Fintype.card G : k) * r.T 1 1 ^ 2 = 1

theorem fourierForm_of_pentagon (r : RawCoefficients G k) (pent : r.ComponentPentagon)
    (unit : @IsUnit (Matrix G G k) (inferInstanceAs (Monoid (Matrix G G k))) r.T) (normal : r = normalized r.chi r.d r.T) :
    FourierForm r := by
  have p : (normalized r.chi r.d r.T).ComponentPentagon := normal ▸ pent
  let h := (componentPentagon_iff_normalRows.mp p)
  let q := h.toRecouplingRows
  refine ⟨normal, q.abmc, q.ambc, q.symmetric unit, fun e => q.separates unit e,
    fun a b => (q.mixedScalar unit a b).2, q.entry, q.mul_comm_of_invertible unit, ?_⟩
  have h₄ := h.mmmm 1 1 1
  have row (b : G) : r.T 1 b = r.T 1 1 := by simpa only [q.one_right, Units.val_one, inv_one, mul_one] using q.entry 1 b
  simp only [row, q.firstColumn,fun b => (q.mixedScalar unit b 1).2, q.one_right] at h₄
  simpa [pow_two,nsmul_eq_mul] using h₄
end
end TYSemigroups.VertexGauge.RawCoefficients
