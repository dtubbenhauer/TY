import TYSemigroups.LocalFourier
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The algebra on the named generators of (6C.2)–(6C.4), its universal
property, and straightening in the paper's ascending site order. -/

namespace TYSemigroups.ClockPresentation

variable {A k : Type*} [CommGroup A] [Field k]
variable {B : Type*} [Ring B] [Algebra k B]
variable {d : ℕ}

/-- The three families of relations for `d = n - 1` sites. Lean indices start at zero. -/
structure Laws (χ : TYBicharacter A k) (u : Fin d → A → B) : Prop where
  one (i) : u i 1 = 1
  mul (i x y) : u i x * u i y = u i (x * y)
  adjacent (i j : Fin d) (h : i.val + 1 = j.val) (x y) :
    u i x * u j y = (χ.value x y)⁻¹ • (u j y * u i x)
  distant (i j : Fin d) (h : i.val + 1 < j.val) (x y) :
    u i x * u j y = u j y * u i x

private abbrev letter (k : Type*) [Field k] (i : Fin d) (x : A) :
    FreeAlgebra k (Fin d × A) := FreeAlgebra.ι k (i,x)

inductive Rel (χ : TYBicharacter A k) (d : ℕ) :
    FreeAlgebra k (Fin d × A) → FreeAlgebra k (Fin d × A) → Prop
  | one (i) : Rel χ d (letter k i 1) 1
  | mul (i x y) : Rel χ d (letter k i x * letter k i y) (letter k i (x * y))
  | adjacent (i j : Fin d) (h : i.val + 1 = j.val) (x y) :
      Rel χ d (letter k i x * letter k j y) ((χ.value x y)⁻¹ • (letter k j y * letter k i x))
  | distant (i j : Fin d) (h : i.val + 1 < j.val) (x y) :
      Rel χ d (letter k i x * letter k j y) (letter k j y * letter k i x)

/-- The quotient of the free algebra on the named local generators. -/
abbrev Presented (χ : TYBicharacter A k) (d : ℕ) := RingQuot (Rel χ d)

noncomputable def generator (χ : TYBicharacter A k) (i : Fin d) (x : A) : Presented χ d :=
  RingQuot.mkAlgHom k (Rel χ d) (letter k i x)

theorem generator_laws (χ : TYBicharacter A k) (d : ℕ) :
    Laws χ (generator (d := d) χ) := by
  constructor
  · intro i
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.one (χ := χ) (d := d) i)
  · intro i x y
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.mul (χ := χ) (d := d) i x y)
  · intro i j h x y
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.adjacent (χ := χ) (d := d) i j h x y)
  · intro i j h x y
    simpa [generator] using RingQuot.mkAlgHom_rel k (Rel.distant (χ := χ) (d := d) i j h x y)

variable {χ : TYBicharacter A k} {u : Fin d → A → B}

private def freeLift (u : Fin d → A → B) := FreeAlgebra.lift k (fun p : Fin d × A => u p.1 p.2)

private theorem respects (h : Laws χ u) : ∀ ⦃a b⦄, Rel χ d a b → freeLift u a = freeLift u b := by
  intro a b r
  cases r with
  | one i => simpa [freeLift, letter] using h.one i
  | mul i x y => simpa [freeLift, letter] using h.mul i x y
  | adjacent i j a x y => simpa [freeLift, letter] using h.adjacent i j a x y
  | distant i j a x y => simpa [freeLift, letter] using h.distant i j a x y

/-- Evaluate a word in any algebra satisfying the displayed relations. -/
noncomputable def lift (h : Laws χ u) : Presented χ d →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨freeLift u, respects h⟩

@[simp] theorem lift_generator (h : Laws χ u) (i : Fin d) (x : A) :
    lift h (generator χ i x) = u i x := by
  simp [lift, generator, freeLift, letter]

/-- The images of the named generators determine an algebra homomorphism. -/
theorem hom_ext {f g : Presented χ d →ₐ[k] B}
    (h : ∀ i x, f (generator χ i x) = g (generator χ i x)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext p
  exact h p.1 p.2

theorem lift_unique (h : Laws χ u) (f : Presented χ d →ₐ[k] B)
    (hf : ∀ i x, f (generator χ i x) = u i x) : f = lift h :=
  hom_ext (fun i x => (hf i x).trans (lift_generator h i x).symm)

/-- Product from the first site to the last, as in (6C.5). -/
def ordered {D : Type*} [Monoid D] (u : Fin d → A → D) (v : Fin d → A) : D :=
  (List.ofFn (fun i => u i (v i))).prod

omit [CommGroup A] in
theorem ordered_succ {u : Fin (d+1) → A → B} (v : Fin (d+1) → A) :
    ordered u v = u 0 (v 0) * ordered (fun i => u i.succ) (fun i => v i.succ) := by
  simp [ordered, List.ofFn_succ]

omit [CommGroup A] in
@[simp] theorem ordered_map {D : Type*} [Ring D] [Algebra k D] (f : B →ₐ[k] D)
    (u : Fin d → A → B) (v : Fin d → A) :
    f (ordered u v) = ordered (fun i x => f (u i x)) v := by
  simp [ordered, map_list_prod, List.map_ofFn, Function.comp_def]

theorem ordered_one (h : Laws χ u) : ordered u (fun _ => 1) = 1 := by
  simp [ordered, h.one, List.ofFn_const]

private theorem tail_laws {u : Fin (d+1) → A → B} (h : Laws χ u) :
    Laws χ (fun i : Fin d => u i.succ) where
  one i := h.one i.succ
  mul i x y := h.mul i.succ x y
  adjacent i j a x y := h.adjacent _ _ (by simpa using congrArg Nat.succ a) x y
  distant i j a x y := h.distant _ _ (by simpa using Nat.succ_lt_succ a) x y

private theorem commute_backward (h : Laws χ u) (i j : Fin d) (hij : i < j) (x y : A) :
    ∃ c : k, u j y * u i x = c • (u i x * u j y) := by
  by_cases ha : i.val + 1 = j.val
  · refine ⟨χ.value x y, ?_⟩
    rw [h.adjacent i j ha x y, smul_smul, mul_inv_cancel₀ (show χ.value x y ≠ 0 from (χ.pairing x y).ne_zero), one_smul]
  · refine ⟨1, ?_⟩
    rw [one_smul, h.distant i j (by omega) x y]

/-- Left multiplying an ordered monomial by one generator gives a scalar
multiple of an ordered monomial. Only moves across earlier sites are used. -/
theorem straighten_left {d : ℕ} {u : Fin d → A → B} (h : Laws χ u)
    (i : Fin d) (x : A) (v : Fin d → A) :
    ∃ (c : k) (w : Fin d → A), u i x * ordered u v = c • ordered u w := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨1, Fin.cons (x * v 0) (fun j => v j.succ), ?_⟩
      rw [one_smul, ordered_succ, ordered_succ, ← mul_assoc, h.mul]
      rfl
    | succ i =>
      obtain ⟨a,ha⟩ := commute_backward h 0 i.succ (Fin.succ_pos _) (v 0) x
      obtain ⟨b,w,hw⟩ := ih (tail_laws h) i (fun j => v j.succ)
      refine ⟨a*b, Fin.cons (v 0) w, ?_⟩
      rw [ordered_succ, ordered_succ, ← mul_assoc, ha, smul_mul_assoc, mul_assoc, hw,
        mul_smul_comm, smul_smul]
      rfl

/-- Closure of the ordered span under multiplication by the named generators. -/
private theorem generator_preserves_span (h : Laws χ u) (i : Fin d) (x : A) {b : B}
    (hb : b ∈ Submodule.span k (Set.range (ordered u))) :
    u i x * b ∈ Submodule.span k (Set.range (ordered u)) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v,rfl⟩ := hb
    obtain ⟨c,w,hw⟩ := straighten_left h i x v
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

/-- Ordered products span the subalgebra generated by any family satisfying
(6C.2)–(6C.4). -/
theorem adjoin_le_orderedSpan (h : Laws χ u) :
    (Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2))).toSubmodule ≤
      Submodule.span k (Set.range (ordered u)) := by
  let P := Submodule.span k (Set.range (ordered u))
  have one_mem : (1 : B) ∈ P := by
    rw [← ordered_one h]
    exact Submodule.subset_span ⟨_, rfl⟩
  intro a ha
  have stable : ∀ b ∈ P, a * b ∈ P := by
    induction ha using Algebra.adjoin_induction with
    | mem _ hx =>
      obtain ⟨⟨i,x⟩,rfl⟩ := hx
      exact fun b hb => generator_preserves_span h i x hb
    | algebraMap r =>
      intro b hb
      rw [← Algebra.smul_def]
      exact P.smul_mem r hb
    | add x y _ _ hx hy =>
      intro b hb
      rw [add_mul]
      exact P.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy =>
      intro b hb
      rw [mul_assoc]
      exact hx _ (hy b hb)
  simpa using stable 1 one_mem

theorem ordered_span_of_generated (h : Laws χ u)
    (hg : Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2)) = ⊤) :
    Submodule.span k (Set.range (ordered u)) = ⊤ := by
  have H := adjoin_le_orderedSpan h
  rw [hg] at H
  exact top_unique H

theorem generator_adjoin (χ : TYBicharacter A k) (d : ℕ) :
    Algebra.adjoin k (Set.range (fun p : Fin d × A => generator χ p.1 p.2)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have H : FreeAlgebra.lift k (fun p : Fin d × A => generator χ p.1 p.2) =
      RingQuot.mkAlgHom k (Rel χ d) := by
    apply FreeAlgebra.hom_ext
    funext p
    simp [generator, letter]
  rw [H, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective k _

theorem presented_ordered_span (χ : TYBicharacter A k) (d : ℕ) :
    Submodule.span k (Set.range (ordered (generator (d := d) χ))) = ⊤ :=
  ordered_span_of_generated (generator_laws χ d) (generator_adjoin χ d)

theorem lift_surjective (h : Laws χ u)
    (hg : Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2)) = ⊤) :
    Function.Surjective (lift h) := by
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← hg]
  apply Algebra.adjoin_le
  rintro _ ⟨p,rfl⟩
  exact ⟨generator χ p.1 p.2, lift_generator h _ _⟩

variable [Fintype A]

/-- If the generated algebra has the predicted dimension, (6C.5) is its
basis, indexed by one group label per site. -/
noncomputable def operatorBasis (h : Laws χ u)
    (hg : Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2)) = ⊤)
    (hd : Module.finrank k B = Fintype.card A ^ d) : Basis (Fin d → A) k B :=
  basisOfTopLeSpanOfCardEqFinrank _ (ordered_span_of_generated h hg).ge
    (by rw [hd, Fintype.card_fun, Fintype.card_fin])

@[simp] theorem operatorBasis_apply (h : Laws χ u)
    (hg : Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2)) = ⊤)
    (hd : Module.finrank k B = Fintype.card A ^ d) (v : Fin d → A) :
    operatorBasis h hg hd v = ordered u v := by
  simp [operatorBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

omit [Fintype A] in
private theorem eval_ordered (h : Laws χ u) (v : Fin d → A) :
    lift h (ordered (generator χ) v) = ordered u v := by
  simp [ordered_map]

omit [Fintype A] in
/-- Faithfulness of evaluation follows from straightening and independence of
the images. No relators beyond (6C.2)–(6C.4) are used. -/
theorem lift_injective_of_independent (h : Laws χ u) (hi : LinearIndependent k (ordered u)) :
    Function.Injective (lift h) := by
  let e := Finsupp.linearCombination k (ordered (generator (d := d) χ))
  have hs : Function.Surjective e := by
    apply LinearMap.range_eq_top.mp
    rw [Finsupp.range_linearCombination]
    exact presented_ordered_span _ _
  have he (v : (Fin d → A) →₀ k) :
      lift h (e v) = Finsupp.linearCombination k (ordered u) v := by
    change (lift h).toLinearMap (Finsupp.linearCombination k _ v) = _
    rw [Finsupp.apply_linearCombination]
    congr 2
    funext w
    exact eval_ordered h w
  intro a b hab
  obtain ⟨v,rfl⟩ := hs a
  obtain ⟨w,rfl⟩ := hs b
  rw [he, he] at hab
  exact congrArg e (hi.finsuppLinearCombination_injective hab)

noncomputable def operatorEquiv (h : Laws χ u)
    (hg : Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2)) = ⊤)
    (hd : Module.finrank k B = Fintype.card A ^ d) : Presented χ d ≃ₐ[k] B :=
  AlgEquiv.ofBijective (lift h)
    ⟨lift_injective_of_independent h (by
      have hi := (operatorBasis h hg hd).linearIndependent
      simpa only [show ⇑(operatorBasis h hg hd) = ordered u from funext (operatorBasis_apply h hg hd)] using hi),
      lift_surjective h hg⟩

@[simp] theorem operatorEquiv_generator (h : Laws χ u)
    (hg : Algebra.adjoin k (Set.range (fun p : Fin d × A => u p.1 p.2)) = ⊤)
    (hd : Module.finrank k B = Fintype.card A ^ d) (i : Fin d) (x : A) :
    operatorEquiv h hg hd (generator χ i x) = u i x := lift_generator h i x

end TYSemigroups.ClockPresentation
