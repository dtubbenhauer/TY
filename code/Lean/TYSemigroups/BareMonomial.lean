import TYSemigroups.RotationChannels

/-!
# The seven monomial rotations

For a triple with at least one black input, every admissible left or right
channel has a partner for the same output. At a red pair adjacent to a
black input, the retraction computes that partner. The imposed equations
therefore identify the spans in both directions, including empty blocks.
-/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ

private theorem bb (x y : S) (t : Option S) :
    t ∈ outputs I (some x) (some y) ↔ t = some (x*y) := by classical simp [outputs, FusionRules.simple]
private theorem bm (x : S) (t : Option S) :
    t ∈ outputs I (some x) none ↔ t = none := by classical simp [outputs, FusionRules.simple]
private theorem mb (x : S) (t : Option S) :
    t ∈ outputs I none (some x) ↔ t = none := by classical simp [outputs, FusionRules.simple]
private theorem mm (t : Option S) :
    t ∈ outputs I none none ↔ ∃ a, some (I.incl a) = t := by classical simp [outputs, FusionRules.simple]

omit [Fintype A] in
private theorem bl (s : S) (a : A) :
    s * I.incl ((I.retraction s)⁻¹ * a) = I.incl a := by
  rw [← I.incl_retraction_mul, mul_inv_cancel_left]

omit [Fintype A] in
private theorem br (s : S) (a : A) :
    I.incl (a * (I.retraction s)⁻¹) * s = I.incl a := by
  rw [← I.incl_mul_retraction, inv_mul_cancel_right]

private abbrev paired {x y z t : Option S}
    (l : LeftChannel I x y z t) (r : RightChannel I x y z t) :=
  ∃ c : k, c ≠ 0 ∧ leftRow D x y z t l = c • rightRow D x y z t r

private theorem unit_row {x y z t} (l : LeftChannel I x y z t) (r : RightChannel I x y z t)
    (h : Recoupling I χ τ (atom k (leftFusion I x y z _ t l.val.property l.property))
      (atom k (rightFusion I x y z _ t r.val.property r.property))) : paired I χ τ l r :=
  ⟨1, one_ne_zero, by simpa only [one_smul] using recoupling_eq I χ τ h⟩

private theorem character_row {x y z t} (l : LeftChannel I x y z t) (r : RightChannel I x y z t)
    (a b : A) (h : Recoupling I χ τ (atom k (leftFusion I x y z _ t l.val.property l.property))
      ((χ.value a b)⁻¹ • atom k (rightFusion I x y z _ t r.val.property r.property))) :
    paired I χ τ l r := by
  refine ⟨_, inv_ne_zero (Units.ne_zero (χ.pairing a b)), ?_⟩
  have hh := recoupling_eq I χ τ h
  change (relationSpace D _ _).mkQ _ = (relationSpace D _ _).mkQ _ at hh
  rw [map_smul] at hh
  exact hh

local macro "outproof" : tactic =>
  `(tactic| simp only [bb, bm, mb, mm, Option.some.injEq, mul_assoc, bl, br, exists_apply_eq_apply'] <;> try exact ⟨_,rfl⟩)

local macro "simple_row" mid:term "," row:term : tactic =>
  `(tactic|
    exact ⟨⟨⟨$mid, by outproof⟩, by outproof⟩, unit_row _ _ _ _ _ $row⟩)

local macro "scalar_row" mid:term "," row:term : tactic =>
  `(tactic|
    exact ⟨⟨⟨$mid, by outproof⟩, by outproof⟩, character_row _ _ _ _ _ _ _ $row⟩)

private theorem partner_right (x y z t : Option S) (h : x.isSome ∨ y.isSome ∨ z.isSome)
    (l : LeftChannel I x y z t) : ∃ r : RightChannel I x y z t, paired I χ τ l r := by
  obtain ⟨⟨e, he⟩, ht⟩ := l
  cases x with
  | none =>
    cases y with
    | none =>
      cases z with
      | none => simp at h
      | some s =>
        obtain ⟨a, rfl⟩ := (mm I _).mp he
        have hroot : t = some (I.incl (a * I.retraction s)) :=
          ((bb I _ _ _).mp ht).trans (congrArg some (I.incl_mul_retraction a s).symm)
        subst t
        refine ⟨⟨⟨none, by outproof⟩, by outproof⟩, ?_⟩
        apply unit_row
        simpa only [mul_inv_cancel_right] using
          (Recoupling.mmb (I := I) (χ := χ) (τ := τ) s (a * I.retraction s))
    | some s =>
      obtain rfl := (mb I _ _).mp he
      cases z with
      | none =>
        obtain ⟨a,rfl⟩ := (mm I _).mp ht
        scalar_row none, (.mbm s a)
      | some v =>
        obtain rfl := (mb I _ _).mp ht
        simple_row (some (s*v)), (.mbb s v)
  | some s =>
    cases y with
    | none =>
      obtain rfl := (bm I _ _).mp he
      cases z with
      | none =>
        obtain ⟨a,rfl⟩ := (mm I _).mp ht
        simple_row (some (I.incl ((I.retraction s)⁻¹ * a))), (.bmm s a)
      | some v =>
        obtain rfl := (mb I _ _).mp ht
        scalar_row none, (.bmb s v)
    | some v =>
      obtain rfl := (bb I _ _ _).mp he
      cases z with
      | none =>
        obtain rfl := (bm I _ _).mp ht
        simple_row none, (.bbm s v)
      | some w =>
        obtain rfl := (bb I _ _ _).mp ht
        simple_row (some (v*w)), (.bbb s v w)

private theorem partner_left (x y z t : Option S) (h : x.isSome ∨ y.isSome ∨ z.isSome)
    (r : RightChannel I x y z t) : ∃ l : LeftChannel I x y z t, paired I χ τ l r := by
  obtain ⟨⟨f, hf⟩, ht⟩ := r
  cases z with
  | none =>
    cases y with
    | none =>
      cases x with
      | none => simp at h
      | some s =>
        obtain ⟨a,rfl⟩ := (mm I _).mp hf
        have hroot : t = some (I.incl (I.retraction s * a)) :=
          ((bb I _ _ _).mp ht).trans (congrArg some (I.incl_retraction_mul s a).symm)
        subst t
        refine ⟨⟨⟨none, by outproof⟩, by outproof⟩, ?_⟩
        apply unit_row
        simpa only [inv_mul_cancel_left] using
          (Recoupling.bmm (I := I) (χ := χ) (τ := τ) s (I.retraction s * a))
    | some s =>
      obtain rfl := (bm I _ _).mp hf
      cases x with
      | none =>
        obtain ⟨a,rfl⟩ := (mm I _).mp ht
        scalar_row none, (.mbm s a)
      | some v =>
        obtain rfl := (bm I _ _).mp ht
        simple_row (some (v*s)), (.bbm v s)
  | some s =>
    cases y with
    | none =>
      obtain rfl := (mb I _ _).mp hf
      cases x with
      | none =>
        obtain ⟨a,rfl⟩ := (mm I _).mp ht
        simple_row (some (I.incl (a*(I.retraction s)⁻¹))), (.mmb s a)
      | some v =>
        obtain rfl := (bm I _ _).mp ht
        scalar_row none, (.bmb v s)
    | some v =>
      obtain rfl := (bb I _ _ _).mp hf
      cases x with
      | none =>
        obtain rfl := (mb I _ _).mp ht
        simple_row none, (.mbb v s)
      | some w =>
        have hroot : t = some ((w*v)*s) :=
          ((bb I _ _ _).mp ht).trans (congrArg some (mul_assoc w v s).symm)
        subst t
        simple_row (some (w*v)), (.bbb w v s)

/-- The fusion projections for the two bracketings generate the same root block
in each of the seven cases with a black input. -/
theorem bareMonomial_span (x y z t : Option S) (h : x.isSome ∨ y.isSome ∨ z.isSome) :
    Submodule.span k (Set.range (leftRow D x y z t)) =
      Submodule.span k (Set.range (rightRow D x y z t)) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨l, rfl⟩
    obtain ⟨r, c, _, hc⟩ := partner_right I χ τ x y z t h l
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,rfl⟩)
  · rintro _ ⟨r, rfl⟩
    obtain ⟨l,c,hc,hl⟩ := partner_left I χ τ x y z t h r
    have hh : rightRow D x y z t r = c⁻¹ • leftRow D x y z t l := by
      rw [hl, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hh]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩)

end TYSemigroups.Diagram
