import TYSemigroups.PathVertices

/-! Matrix coefficients of the two three-leaf projection trees, in the regular path model. -/
namespace TYSemigroups.PathTensor

open VertexGauge.RawCoefficients ChannelKernels

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
open scoped Classical

variable (χ : TYBicharacter A k) (τ : k)

omit [Fintype A] in
private theorem tensor_left_entry (r s t e o q : Option A) (p : Path [e,t] o q)
    (z : Path [r,s,t] o q) :
    tensor (project χ τ r s e) (identity k [t]) o q p z =
      if p.1 = z.2.2.1 then backward χ τ r s z.2.2.1 o e z.1 else 0 := by
  classical
  obtain ⟨l, ⟨hr⟩, b, ⟨hs⟩, tpath⟩ := z
  obtain ⟨b', ⟨he⟩, tpath'⟩ := p
  change tensor _ _ o q (join (edge he) tpath') (join (u := [r,s]) (v := [t]) (⟨l, ⟨hr⟩, edge hs⟩ : Path [r,s] o b) tpath) =
    if b' = b then backward χ τ r s b o e l else 0
  by_cases hb : b' = b
  · subst b'
    simp [project, identity, Matrix.one_apply, Subsingleton.elim tpath' tpath]
  · rw [tensor_join_ne _ _ hb, if_neg hb]

omit [Fintype A] in
private theorem tensor_right_entry (r s t h o q : Option A) (p : Path [r,h] o q)
    (z : Path [r,s,t] o q) :
    tensor (identity k [r]) (project χ τ s t h) o q p z =
      if p.1 = z.1 then backward χ τ s t q z.1 h z.2.2.1 else 0 := by
  classical
  obtain ⟨l, ⟨hr⟩, z⟩ := z
  obtain ⟨l', ⟨hr'⟩, hp⟩ := p
  change tensor _ _ o q (join (edge hr') hp) (join (edge hr) z) =
    if l' = l then backward χ τ s t q l h z.1 else 0
  by_cases hl : l' = l
  · subst l'
    simp [project, identity, Matrix.one_apply]
  · rw [tensor_join_ne _ _ hl, if_neg hl]

private theorem sum_middle_delta (x y o q a : Option A) (F : Option A → k)
    (off : ¬(admissible y q a ∧ admissible x a o) → F a = 0) :
    (∑ p : Path [x,y] o q, if p.1 = a then F p.1 else 0) = F a := by
  classical
  calc
    _ = ∑ p : {f // admissible y q f ∧ admissible x f o}, if p.val = a then F p.val else 0 :=
      (middleEquiv x y o q).sum_comp _
    _ = _ := by
      by_cases ha : admissible y q a ∧ admissible x a o
      · rw [Finset.sum_eq_single (⟨a,ha⟩ : {f // admissible y q f ∧ admissible x f o})]
        · simp
        · intro b _ h
          exact if_neg (fun e => h (Subtype.ext e))
        · simp
      · rw [off ha]
        apply Finset.sum_eq_zero
        intro b _
        apply if_neg
        intro e
        exact ha (e ▸ b.property)

/-- Fuse the first two letters and then the resulting output with the third. -/
theorem leftFusion_entry (r s t e f o q : Option A) (row : Path [f] o q) (z : Path [r,s,t] o q) :
    comp (tensor (project χ τ r s e) (identity k [t])) (project χ τ e t f) o q row z =
    backward χ τ r s z.2.2.1 o e z.1 * backward χ τ e t q o f z.2.2.1 := by
  classical
  rw [comp, Matrix.mul_apply]
  simp_rw [tensor_left_entry, mul_ite, mul_zero]
  change (∑ p : Path [e,t] o q, if p.1 = z.2.2.1 then
    backward χ τ e t q o f p.1 * backward χ τ r s z.2.2.1 o e z.1 else 0) = _
  rw [sum_middle_delta e t o q z.2.2.1 (fun i => backward χ τ e t q o f i *
    backward χ τ r s z.2.2.1 o e z.1)]
  · apply mul_comm
  · intro bad
    have hn : ¬admissible e z.2.2.1 o := fun h => bad ⟨edgeCondition z.2.2.2.2, h⟩
    simp [backward, entry, hn]

/-- Fuse the last two letters first. -/
theorem rightFusion_entry (r s t h f o q : Option A) (row : Path [f] o q) (z : Path [r,s,t] o q) :
    comp (tensor (identity k [r]) (project χ τ s t h)) (project χ τ r h f) o q row z =
    backward χ τ s t q z.1 h z.2.2.1 * backward χ τ r h q o f z.1 := by
  classical
  rw [comp, Matrix.mul_apply]
  simp_rw [tensor_right_entry, mul_ite, mul_zero]
  change (∑ p : Path [r,h] o q, if p.1 = z.1 then
    backward χ τ r h q o f p.1 * backward χ τ s t q z.1 h z.2.2.1 else 0) = _
  rw [sum_middle_delta r h o q z.1 (fun i => backward χ τ r h q o f i *
    backward χ τ s t q z.1 h z.2.2.1)]
  · apply mul_comm
  · intro bad
    have hn : ¬admissible h q z.1 := fun hq => bad ⟨hq, z.2.1.down⟩
    simp [backward, entry, hn]

end TYSemigroups.PathTensor
