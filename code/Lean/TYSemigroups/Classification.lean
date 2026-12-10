import TYSemigroups.GroupIdeal
import TYSemigroups.Multiplicity
import TYSemigroups.Translations
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Nonzero stationary multiplicities

Lemma 3C.4 of Cao and Tubbenhauer. The multiplicity function takes values in
the natural numbers. The ambient semigroup has no chosen unit, and the group
ideal need not be abelian.
-/

namespace TYSemigroups

universe u v

namespace GroupIdeal

variable {S : Type u} {A : Type v} [Semigroup S] [Group A] (I : GroupIdeal A S)

/-- Put multiplicity `d` on the image of the ideal and zero elsewhere. -/
noncomputable def multiplicity (d : ℕ) (s : S) : ℕ := by
  classical
  exact if s ∈ Set.range I.incl then d else 0

@[simp] theorem multiplicity_incl (d : ℕ) (a : A) :
    I.multiplicity d (I.incl a) = d := by
  classical
  simp [multiplicity, Set.mem_range_self]

/-- For a positive coefficient, the support is precisely the embedded ideal. -/
theorem multiplicity_pos_iff {d : ℕ} (hd : 0 < d) (s : S) :
    0 < I.multiplicity d s ↔ s ∈ Set.range I.incl := by
  classical
  by_cases hs : s ∈ Set.range I.incl <;> simp [multiplicity, hs, hd]

variable [Fintype S]

/-- A map permuting the ideal preserves the multiplicity of every fibre.
Points outside the ideal may have arbitrary images. -/
theorem multiplicity_eq_fiberMass (d : ℕ) (f : S → S) (p : A → A)
    (hp : Function.Bijective p) (hf : ∀ a, f (I.incl a) = I.incl (p a)) (t : S) :
    I.multiplicity d t = fiberMass f (I.multiplicity d) t := by
  classical
  have mem_of_pos (x : S) (hx : 0 < I.multiplicity d x) : x ∈ Set.range I.incl := by
    by_contra h
    simp [multiplicity, h] at hx
  by_cases ht : t ∈ Set.range I.incl
  · obtain ⟨c, rfl⟩ := ht
    obtain ⟨b, hb⟩ := hp.surjective c
    have hpre : f (I.incl b) = I.incl c := (hf b).trans (congrArg I.incl hb)
    have huniq (x : S) (hx : f x = I.incl c) (hxpos : 0 < I.multiplicity d x) :
        x = I.incl b := by
      obtain ⟨a, rfl⟩ := mem_of_pos x hxpos
      apply congrArg I.incl
      apply hp.injective
      apply I.incl_injective
      exact (hf a).symm.trans (hx.trans (congrArg I.incl hb.symm))
    rw [fiberMass_eq_of_unique_positive hpre huniq, I.multiplicity_incl, I.multiplicity_incl]
  · have hzero : fiberMass f (I.multiplicity d) t = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      obtain ⟨x, hx, hxp⟩ := fiberMass_pos_iff.mp hpos
      obtain ⟨a, rfl⟩ := mem_of_pos x hxp
      exact ht ⟨p a, (hf a).symm.trans hx⟩
    simp [multiplicity, ht, hzero]

/-- The converse in Lemma 3C.4, also valid for coefficient zero. -/
theorem multiplicity_equations (d : ℕ) : MultiplicityEquations (I.multiplicity d) where
  left s t := I.multiplicity_eq_fiberMass d (s * ·) (I.retraction s * ·)
    (Group.mulLeft_bijective _) (fun a => (I.incl_retraction_mul s a).symm) t
  right s t := I.multiplicity_eq_fiberMass d (· * s) (· * I.retraction s)
    (Group.mulRight_bijective _) (fun a => (I.incl_mul_retraction a s).symm) t

end GroupIdeal

variable {S : Type u} [Semigroup S] [Fintype S] {n : S → ℕ}

/-- The forward direction of Lemma 3C.4, with an actual group on the
positive-support subtype and its canonical inclusion into `S`. -/
theorem MultiplicityEquations.exists_support_group_ideal
    (h : MultiplicityEquations n) (hn : n ≠ 0) :
    ∃ (g : Group (PositiveSupport n)) (I : @GroupIdeal (PositiveSupport n) S g _),
      (∀ a, I.incl a = a.val) ∧ ∃ d : ℕ, 0 < d ∧ n = I.multiplicity d := by
  classical
  have hs : ∃ t, 0 < n t := by
    by_contra he
    apply hn
    funext t
    exact Nat.eq_zero_of_not_pos (fun ht => he ⟨t, ht⟩)
  obtain ⟨t, ht⟩ := hs
  let a₀ : PositiveSupport n := ⟨t, ht⟩
  letI : Nonempty (PositiveSupport n) := ⟨a₀⟩
  letI : Semigroup (PositiveSupport n) :=
    { mul := fun a b => ⟨a.val * b.val, h.left_pos a.val b⟩
      mul_assoc := fun a b c => Subtype.ext (mul_assoc a.val b.val c.val) }
  letI g : Group (PositiveSupport n) :=
    groupOfBijectiveTranslations (fun a => h.leftMap_bijective a.val)
      (fun a => h.rightMap_bijective a.val)
  let I : GroupIdeal (PositiveSupport n) S :=
    { incl := { toFun := Subtype.val, map_mul' := fun _ _ => rfl }
      incl_injective := Subtype.val_injective
      left_closed := fun s a => ⟨⟨s * a.val, h.left_pos s a⟩, rfl⟩
      right_closed := fun a s => ⟨⟨a.val * s, h.right_pos a s⟩, rfl⟩ }
  refine ⟨g, I, fun _ => rfl, n t, ht, ?_⟩
  funext x
  by_cases hx : 0 < n x
  · let a : PositiveSupport n := ⟨x, hx⟩
    change n a.val = I.multiplicity (n t) (I.incl a)
    rw [I.multiplicity_incl]
    exact h.constant_on_support a a₀
  · have hnot : x ∉ Set.range I.incl := by
      rintro ⟨a, rfl⟩
      exact hx a.property
    simp [GroupIdeal.multiplicity, hnot, Nat.eq_zero_of_not_pos hx]

/-- Lemma 3C.4. The nonzero solutions of (3C.3) are exactly the positive
constant multiples of indicators of two-sided group ideals. -/
theorem nonzero_multiplicityEquations_iff :
    (n ≠ 0 ∧ MultiplicityEquations n) ↔
      ∃ (A : Type u) (g : Group A) (I : @GroupIdeal A S g _) (d : ℕ),
        0 < d ∧ n = I.multiplicity d := by
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨g, I, _, d, hd, hn'⟩ := h.exists_support_group_ideal hn
    exact ⟨PositiveSupport n, g, I, d, hd, hn'⟩
  · rintro ⟨A, g, I, d, hd, rfl⟩
    refine ⟨?_, I.multiplicity_equations d⟩
    intro he
    have hz := congrFun he (I.incl (1 : A))
    rw [I.multiplicity_incl] at hz
    exact (Nat.ne_of_gt hd) hz

end TYSemigroups
