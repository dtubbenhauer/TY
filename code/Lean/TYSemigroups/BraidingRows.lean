import TYSemigroups.BraidingHexagon
import TYSemigroups.BraidingGauss

/-! The eight rows of the positive hexagon in the normal gauge.
The opposite hexagon is obtained by reversing every crossing. -/
namespace TYSemigroups.Diagram.Braiding
open VertexGauge.RawCoefficients
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

@[ext] structure Coefficients (A S k : Type*) [Field k] where
  black : S → S → kˣ
  left : S → kˣ
  right : S → kˣ
  red : A → kˣ

namespace Coefficients
variable (d : Coefficients A S k)

noncomputable def value (x y t : Option S) : kˣ := match x,y,t with
  | some s, some v, _ => d.black s v
  | some s, none, _ => d.left s
  | none, some s, _ => d.right s
  | none, none, some s => d.red (I.retraction s)
  | none, none, none => 1

noncomputable def weights : Weights I k := fun x y t _ => d.value I x y t

def reverse : Coefficients A S k where
  black s t := (d.black t s)⁻¹
  left s := (d.right s)⁻¹
  right s := (d.left s)⁻¹
  red a := (d.red a)⁻¹

omit [Fintype S] in
theorem reverse_weights (hc : ∀ s t : S, s*t=t*s) :
    d.reverse.weights I = reverseWeights I hc (d.weights I) := by
  funext x y t h
  cases x <;> cases y <;> cases t <;> simp [weights, value, reverseWeights, reverse]

noncomputable def ofWeights (w : Weights I k) : Coefficients A S k where
  black s t := w (some s) (some t) (some (s*t)) (by simp [outputs,FusionRules.simple])
  left s := w (some s) none none (by simp [outputs,FusionRules.simple])
  right s := w none (some s) none (by simp [outputs,FusionRules.simple])
  red a := w none none (some (I.incl a)) (by simp [outputs,FusionRules.simple])

/-- The four types of vertices exhaust the binary channel coefficients. -/
noncomputable def weightsEquiv : Coefficients A S k ≃ Weights I k where
  toFun := weights I
  invFun := ofWeights I
  left_inv c := by ext <;> simp [ofWeights, weights, value, I.retraction_incl]
  right_inv w := by
    funext x y t h
    cases x <;> cases y <;> simp [outputs,FusionRules.simple] at h
    · obtain ⟨a,rfl⟩ := h
      simp [weights, value, ofWeights, I.retraction_incl]
    all_goals subst t; rfl

/-- The seven scalar rows and the Fourier row for three red inputs. -/
structure Rows : Prop where
  bbb : ∀ s t u, d.black s (t*u) = d.black s t * d.black s u
  bbm : ∀ s t, d.left s * χ.pairing (I.retraction t) (I.retraction s) = d.black s t * d.left s
  bmb : ∀ s t, χ.pairing (I.retraction s) (I.retraction t) * d.left s = d.left s * d.black s t
  mbb : ∀ s t, d.right (s*t) = d.right s * χ.pairing (I.retraction s) (I.retraction t) * d.right t
  bmm : ∀ s a, d.black s (I.incl ((I.retraction s)⁻¹*a)) =
    d.left s * χ.pairing (I.retraction s) a * d.left s
  mbm : ∀ s a, χ.pairing (I.retraction s) (I.retraction s*a) * d.red (I.retraction s*a) =
    d.right s * d.red a
  mmb : ∀ s a, d.red (a*I.retraction s) * χ.pairing (I.retraction s) (a*I.retraction s) =
    d.red a * d.right s
  mmm : ∀ a c, (∑ b, χ.fourier τ b a * (d.right (I.incl b) : k) * χ.fourier τ c b) =
    (d.red a : k) * χ.fourier τ c a * (d.red c : k)

private noncomputable def amplitude (x y z t l r : Option S) : k :=
  (normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ)).scalar (localLabel I x) (localLabel I y)
    (localLabel I z) (localLabel I t) (localLabel I l) (localLabel I r)

omit [Fintype S] in
private theorem Fentry_allowed {x y z t l r : Option S}
    (h₁ : l ∈ outputs I x y) (h₂ : t ∈ outputs I l z)
    (h₃ : r ∈ outputs I y z) (h₄ : t ∈ outputs I x r) :
    Fentry I χ (τ := τ) x y z t l r = amplitude I χ (τ := τ) x y z t l r := by
  have ad {x y t : Option S} (h : t ∈ outputs I x y) :
      admissible (localLabel I x) (localLabel I y) (localLabel I t) :=
    (outputEquiv I x y ⟨t,h⟩).2
  simp only [Fentry, ChannelKernels.forward, entry, ad h₁, ad h₂, ad h₃, ad h₄,
    and_self, if_true, amplitude]

private theorem single_row (hc : ∀ s t : S, s*t=t*s) {x y z t : Option S}
    (l : LeftChannel I x y z t) (b : RightChannel I y x z t) (r : RightChannel I x y z t)
    (only : ∀ p : RightChannel I x y z t, p = r) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    amplitude I χ (τ := τ) x y z t l.1.1 r.1.1 * (d.weights I x r.1.1 t r.2 : k) *
      amplitude I χ (τ := τ) y z x t r.1.1 b.1.1 =
    (d.weights I x y _ l.1.2 : k) * amplitude I χ (τ := τ) y x z t l.1.1 b.1.1 *
      (d.weights I x z _ b.1.2 : k) := by
  classical
  rw [hexLeft, Finset.sum_eq_single r, hexRight,
    Fentry_allowed I χ l.1.2 l.2 r.1.2 r.2,
    Fentry_allowed I χ r.1.2 (swapAllowed I hc r.2) (swapAllowed I hc b.1.2) b.2,
    Fentry_allowed I χ (swapAllowed I hc l.1.2) l.2 b.1.2 b.2]
  · intro p _ hn
    exact (hn (only p)).elim
  · simp


omit [Fintype S] in
private theorem permute (hc : ∀ a b : S, a*b=b*a) (s t u : S) : s*t*u = t*(s*u) := by
  rw [hc s t, mul_assoc]

omit [Fintype S] in
private theorem memBB (s t : S) (v : Option S) :
    v ∈ outputs I (some s) (some t) ↔ v = some (s*t) := by simp [outputs,FusionRules.simple]
omit [Fintype S] in
private theorem memMM (s : S) :
    some s ∈ outputs I none none ↔ ∃ a, I.incl a = s := by simp [outputs,FusionRules.simple]
omit [Fintype S] in
private theorem memIdeal (a : A) : some (I.incl a) ∈ outputs I none none :=
  (memMM I _).2 ⟨a,rfl⟩

local macro "fusion_mem" : tactic =>
  `(tactic| first
    | exact memIdeal _ _
    | (simp only [memBB, Option.some.injEq, ← GroupIdeal.incl_retraction_mul, ← GroupIdeal.incl_mul_retraction,
        mul_inv_cancel_left, memIdeal, mul_assoc] <;> done)
    | (simp only [memBB, Option.some.injEq]; exact permute (by assumption) _ _ _)
    | (simp [outputs, FusionRules.simple] <;> done))

private theorem row_bbb (hc : ∀ a b : S, a*b=b*a) (s v u : S)
    (l : LeftChannel I (some s) (some v) (some u) (some (s*v*u)))
    (b : RightChannel I (some v) (some s) (some u) (some (s*v*u)))
    (hl : l.1.1 = (some (s*v))) (hb : b.1.1 = (some (s*u))) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    d.black s (v*u) = d.black s v * d.black s u := by
  classical
  let r : RightChannel I (some s) (some v) (some u) (some (s*v*u)) := ⟨⟨(some (v*u)),by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I (some s) (some v) (some u) (some (s*v*u))) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = (some (v*u))
    simpa [outputs,FusionRules.simple] using hv
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]

private theorem row_bbm (hc : ∀ a b : S, a*b=b*a) (s v : S)
    (l : LeftChannel I (some s) (some v) none none)
    (b : RightChannel I (some v) (some s) none none)
    (hl : l.1.1 = (some (s*v))) (hb : b.1.1 = none) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    d.left s * χ.pairing (I.retraction v) (I.retraction s) = d.black s v * d.left s := by
  classical
  let r : RightChannel I (some s) (some v) none none := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I (some s) (some v) none none) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = none
    simpa [outputs,FusionRules.simple] using hv
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]

private theorem row_bmb (hc : ∀ a b : S, a*b=b*a) (s u : S)
    (l : LeftChannel I (some s) none (some u) none)
    (b : RightChannel I none (some s) (some u) none)
    (hl : l.1.1 = none) (hb : b.1.1 = (some (s*u))) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    χ.pairing (I.retraction s) (I.retraction u) * d.left s = d.left s * d.black s u := by
  classical
  let r : RightChannel I (some s) none (some u) none := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I (some s) none (some u) none) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = none
    simpa [outputs,FusionRules.simple] using hv
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]

private theorem row_mbb (hc : ∀ a b : S, a*b=b*a) (v u : S)
    (l : LeftChannel I none (some v) (some u) none)
    (b : RightChannel I (some v) none (some u) none)
    (hl : l.1.1 = none) (hb : b.1.1 = none) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    d.right (v*u) = d.right v * χ.pairing (I.retraction v) (I.retraction u) * d.right u := by
  classical
  let r : RightChannel I none (some v) (some u) none := ⟨⟨(some (v*u)),by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I none (some v) (some u) none) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = (some (v*u))
    simpa [outputs,FusionRules.simple] using hv
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]

private theorem row_bmm (hc : ∀ a b : S, a*b=b*a) (s : S) (a : A)
    (l : LeftChannel I (some s) none none (some (I.incl a)))
    (b : RightChannel I none (some s) none (some (I.incl a)))
    (hl : l.1.1 = none) (hb : b.1.1 = none) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    d.black s (I.incl ((I.retraction s)⁻¹*a)) = d.left s * χ.pairing (I.retraction s) a * d.left s := by
  classical
  let r : RightChannel I (some s) none none (some (I.incl a)) := ⟨⟨(some (I.incl ((I.retraction s)⁻¹*a))),by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I (some s) none none (some (I.incl a))) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = (some (I.incl ((I.retraction s)⁻¹*a)))
    obtain ⟨b,rfl⟩ : ∃ b, some (I.incl b) = mid := by simpa [outputs,FusionRules.simple] using hv
    have eq : a = I.retraction s * b := I.incl_injective (by simpa [outputs,FusionRules.simple,I.incl_retraction_mul] using ht)
    rw [eq, inv_mul_cancel_left]
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]

private theorem row_mbm (hc : ∀ a b : S, a*b=b*a) (s : S) (a : A)
    (l : LeftChannel I none (some s) none (some (s*I.incl a)))
    (b : RightChannel I (some s) none none (some (s*I.incl a)))
    (hl : l.1.1 = none) (hb : b.1.1 = (some (I.incl a))) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    χ.pairing (I.retraction s) (I.retraction s*a) * d.red (I.retraction s*a) = d.right s * d.red a := by
  classical
  let r : RightChannel I none (some s) none (some (s*I.incl a)) := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I none (some s) none (some (s*I.incl a))) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = none
    simpa [outputs,FusionRules.simple] using hv
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]

private theorem row_mmb (hc : ∀ a b : S, a*b=b*a) (s : S) (a : A)
    (l : LeftChannel I none none (some s) (some (I.incl a*s)))
    (b : RightChannel I none none (some s) (some (I.incl a*s)))
    (hl : l.1.1 = (some (I.incl a))) (hb : b.1.1 = none) :
    (hexLeft I χ (τ := τ) (d.weights I) l b = hexRight I χ (τ := τ) (d.weights I) l b) ↔
    d.red (a*I.retraction s) * χ.pairing (I.retraction s) (a*I.retraction s) = d.red a * d.right s := by
  classical
  let r : RightChannel I none none (some s) (some (I.incl a*s)) := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
  have unique (p : RightChannel I none none (some s) (some (I.incl a*s))) : p = r := by
    obtain ⟨⟨mid,hv⟩,ht⟩ := p
    apply Subtype.ext
    apply Subtype.ext
    change mid = none
    simpa [outputs,FusionRules.simple] using hv
  rw [single_row I χ d hc l b r unique]
  simp [amplitude, normalized, scalar, weights, value, hl, hb, r, localLabel, I.retraction_incl,
    ← Units.val_mul, ← Units.ext_iff]


private noncomputable def redMiddles : A ≃ RightChannel I none none none none :=
  Equiv.ofBijective (redRightChannel I) ⟨fun _ _ h => I.incl_injective (Option.some.inj
    (congrArg (fun p : RightChannel I none none none none => p.1.1) h)), by
    rintro ⟨⟨v,hv⟩,h⟩
    obtain ⟨a,rfl⟩ : ∃ a, some (I.incl a) = v := by simpa [outputs,FusionRules.simple] using hv
    exact ⟨a,rfl⟩⟩

private theorem row_mmm (a c : A) :
    (hexLeft I χ (τ := τ) (d.weights I) (redLeftChannel I a) (redRightChannel I c) =
      hexRight I χ (τ := τ) (d.weights I) (redLeftChannel I a) (redRightChannel I c)) ↔
    (∑ b, χ.fourier τ b a * (d.right (I.incl b) : k) * χ.fourier τ c b) =
      (d.red a : k) * χ.fourier τ c a * (d.red c : k) := by
  classical
  rw [hexLeft, ← (redMiddles I).sum_comp]
  simp [redMiddles, Equiv.ofBijective_apply, redLeftChannel, redRightChannel, hexRight, weights, value,
    Fentry, ChannelKernels.forward, entry, admissible, normalized, scalar, localLabel, I.retraction_incl]

/-- All input colours of (8A.1), with the actual associator and the admissible
ambient channels. A red triple contributes the full matrix product. -/
theorem vertexHexagon_iff (hc : ∀ a b : S, a*b=b*a) :
    VertexHexagon I χ (τ := τ) (d.weights I) ↔ Rows I χ (τ := τ) d := by
  classical
  constructor
  · intro h
    constructor
    · intro s v u
      let l : LeftChannel I (some s) (some v) (some u) (some (s*v*u)) := ⟨⟨(some (s*v)),by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I (some v) (some s) (some u) (some (s*v*u)) := ⟨⟨(some (s*u)),by fusion_mem⟩,by fusion_mem⟩
      exact (row_bbb I χ d hc s v u l b rfl rfl).mp (h _ _ _ _ l b)
    · intro s v
      let l : LeftChannel I (some s) (some v) none none := ⟨⟨(some (s*v)),by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I (some v) (some s) none none := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      exact (row_bbm I χ d hc s v l b rfl rfl).mp (h _ _ _ _ l b)
    · intro s u
      let l : LeftChannel I (some s) none (some u) none := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I none (some s) (some u) none := ⟨⟨(some (s*u)),by fusion_mem⟩,by fusion_mem⟩
      exact (row_bmb I χ d hc s u l b rfl rfl).mp (h _ _ _ _ l b)
    · intro v u
      let l : LeftChannel I none (some v) (some u) none := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I (some v) none (some u) none := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      exact (row_mbb I χ d hc v u l b rfl rfl).mp (h _ _ _ _ l b)
    · intro s a
      let l : LeftChannel I (some s) none none (some (I.incl a)) := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I none (some s) none (some (I.incl a)) := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      exact (row_bmm I χ d hc s a l b rfl rfl).mp (h _ _ _ _ l b)
    · intro s a
      let l : LeftChannel I none (some s) none (some (s*I.incl a)) := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I (some s) none none (some (s*I.incl a)) := ⟨⟨(some (I.incl a)),by fusion_mem⟩,by fusion_mem⟩
      exact (row_mbm I χ d hc s a l b rfl rfl).mp (h _ _ _ _ l b)
    · intro s a
      let l : LeftChannel I none none (some s) (some (I.incl a*s)) := ⟨⟨(some (I.incl a)),by fusion_mem⟩,by fusion_mem⟩
      let b : RightChannel I none none (some s) (some (I.incl a*s)) := ⟨⟨none,by fusion_mem⟩,by fusion_mem⟩
      exact (row_mmb I χ d hc s a l b rfl rfl).mp (h _ _ _ _ l b)
    · intro a c
      exact (row_mmm I χ d a c).mp (h _ _ _ _ _ _)
  · intro h x y z t l b
    obtain ⟨⟨l,hl⟩,ht⟩ := l
    obtain ⟨⟨b,hb⟩,ho⟩ := b
    cases x <;> cases y <;> cases z
    all_goals simp [outputs,FusionRules.simple] at hl hb
    all_goals first | subst l | obtain ⟨a,rfl⟩ := hl
    all_goals first | subst b | obtain ⟨c,rfl⟩ := hb
    all_goals simp [outputs,FusionRules.simple] at ht ho
    · subst t
      exact (row_mmm I χ d _ _).mpr (h.mmm _ _)
    · subst t
      exact (row_mmb I χ d hc _ _ _ _ rfl rfl).mpr (h.mmb _ _)
    · subst t
      exact (row_mbm I χ d hc _ _ _ _ rfl rfl).mpr (h.mbm _ _)
    · subst t
      exact (row_mbb I χ d hc _ _ _ _ rfl rfl).mpr (h.mbb _ _)
    · obtain ⟨a,rfl⟩ := ht
      exact (row_bmm I χ d hc _ _ _ _ rfl rfl).mpr (h.bmm _ _)
    · subst t
      exact (row_bmb I χ d hc _ _ _ _ rfl rfl).mpr (h.bmb _ _)
    · subst t
      exact (row_bbm I χ d hc _ _ _ _ rfl rfl).mpr (h.bbm _ _)
    · subst t
      exact (row_bbb I χ d hc _ _ _ _ _ rfl rfl).mpr (h.bbb _ _ _)

end Coefficients
end TYSemigroups.Diagram.Braiding
