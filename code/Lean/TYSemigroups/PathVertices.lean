import TYSemigroups.PathTensor
import TYSemigroups.ChannelKernels
import TYSemigroups.PathOutputs

/-! Projection and inclusion of an actual trivalent vertex in the right regular path model. -/

namespace TYSemigroups.PathTensor

open VertexGauge.RawCoefficients ChannelKernels

variable {A k : Type*} [CommGroup A] [Field k] [Fintype A]

/-- A path with one edge is precisely its admissibility witness. -/
def edge {x o q : Option A} (h : admissible x q o) : Path [x] o q := ⟨q, ⟨h⟩, ⟨⟨rfl⟩⟩⟩

def edgeCondition {x o q : Option A} (p : Path [x] o q) : admissible x q o := by
  obtain ⟨b, ⟨h⟩, ⟨⟨rfl⟩⟩⟩ := p
  exact h

omit [Fintype A] in
@[simp] theorem edge_eta {x o q : Option A} (p : Path [x] o q) : edge (edgeCondition p) = p := by
  obtain ⟨b, ⟨h⟩, ⟨⟨rfl⟩⟩⟩ := p
  rfl

instance {x o q : Option A} : Subsingleton (Path [x] o q) :=
  ⟨fun p r => (edge_eta p).symm.trans (edge_eta r)⟩

/-- Record the intermediate label of a two-edge right comb. -/
def middleEquiv (x y o q : Option A) :
    Path [x,y] o q ≃ {f // admissible y q f ∧ admissible x f o} where
  toFun p := ⟨p.1, edgeCondition p.2.2, p.2.1.down⟩
  invFun f := ⟨f.val, ⟨f.property.2⟩, edge f.property.1⟩
  left_inv := by
    rintro ⟨f, ⟨h⟩, p⟩
    dsimp
    rw [edge_eta]
  right_inv _ := rfl

variable (χ : TYBicharacter A k) (τ : k)

noncomputable def project (x y t : Option A) : Hom k [x,y] [t] :=
  fun o q _ p => backward χ τ x y q o t p.1

noncomputable def includeChannel (x y t : Option A) : Hom k [t] [x,y] :=
  fun o q p _ => forward χ τ x y q o t p.1

private theorem sum_paths_two (x y o q : Option A) (F : Option A → k)
    (hz : ∀ f, ¬(admissible y q f ∧ admissible x f o) → F f = 0) :
    ∑ p : Path [x,y] o q, F p.1 = ∑ f, F f := by
  classical
  calc
    _ = ∑ f : {f // admissible y q f ∧ admissible x f o}, F f.val :=
      (middleEquiv x y o q).sum_comp (fun f => F f.val)
    _ = _ := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun f => admissible y q f ∧ admissible x f o))
          (by simp)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f _ hf
      exact hz f (by simpa using hf)

open scoped Classical in
theorem include_project (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (x y e d : Option A) (he : admissible x y e) (hd : admissible x y d) (o q : Option A)
    (v : Path [d] o q) (u : Path [e] o q) :
    comp (includeChannel χ τ x y e) (project χ τ x y d) o q v u = if d = e then 1 else 0 := by
  classical
  change (∑ p : Path [x,y] o q, backward χ τ x y q o d p.1 * forward χ τ x y q o e p.1) = _
  rw [sum_paths_two x y o q (fun f => backward χ τ x y q o d f * forward χ τ x y q o e f)]
  · exact backward_forward χ τ hτ x y q o d e ⟨hd, edgeCondition v⟩ ⟨he, edgeCondition u⟩
  · intro f hf
    by_cases a : admissible y q f
    · have b : ¬admissible x f o := fun b => hf ⟨a,b⟩
      simp [backward, entry, b]
    · simp [backward, entry, a]

/-- The composite through a chosen output uses the unique edge at that output.
When there is no such edge the zero-extended kernel contributes zero. -/
theorem project_include (x y e o q : Option A) (p r : Path [x,y] o q) :
    comp (project χ τ x y e) (includeChannel χ τ x y e) o q p r =
      forward χ τ x y q o e p.1 * backward χ τ x y q o e r.1 := by
  classical
  change (∑ _j : Path [e] o q, forward χ τ x y q o e p.1 * backward χ τ x y q o e r.1) = _
  by_cases h : admissible e q o
  · letI : Unique (Path [e] o q) := uniqueOfSubsingleton (edge h)
    simp
  · simp [forward, entry, h]

open scoped Classical in
/-- The binary projections and inclusions resolve the identity on each two-edge block. -/
theorem vertex_total (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (x y o q : Option A) (p r : Path [x,y] o q) :
    ∑ e : {e // admissible x y e}, comp (project χ τ x y e.val)
        (includeChannel χ τ x y e.val) o q p r = identity k [x,y] o q p r := by
  classical
  simp_rw [project_include]
  rw [← Finset.sum_subtype (Finset.univ.filter (admissible x y)) (by simp)
    (fun e => forward χ τ x y q o e p.1 * backward χ τ x y q o e r.1)]
  rw [Finset.sum_subset (Finset.filter_subset _ Finset.univ) (fun e _ he => by
    have h : ¬admissible x y e := by simpa using he
    simp [forward, entry, h])]
  rw [forward_backward χ τ hτ x y q o p.1 r.1 ((middleEquiv x y o q p).property)
    ((middleEquiv x y o q r).property)]
  have eqv : p.1 = r.1 ↔ p = r :=
    ⟨fun h => (middleEquiv x y o q).injective (Subtype.ext h), fun h => h ▸ rfl⟩
  simp [identity, Matrix.one_apply, eqv]

open scoped Classical in
/-- The same sum is indexed by the actual outputs of an ambient vertex. -/
theorem ambient_vertex_total {S : Type*} [Semigroup S] (I : GroupIdeal A S)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (x y : Option S) (o q : Option A)
    (p r : Path [Diagram.localLabel I x, Diagram.localLabel I y] o q) :
    ∑ t : Diagram.outputs I x y, comp
      (project χ τ (Diagram.localLabel I x) (Diagram.localLabel I y) (Diagram.localLabel I t.val))
      (includeChannel χ τ (Diagram.localLabel I x) (Diagram.localLabel I y) (Diagram.localLabel I t.val)) o q p r =
      identity k _ o q p r :=
  ((Diagram.outputEquiv I x y).sum_comp (fun t => comp
    (project χ τ _ _ t.val) (includeChannel χ τ _ _ t.val) o q p r)).trans
    (vertex_total χ τ hτ _ _ o q p r)

end TYSemigroups.PathTensor
