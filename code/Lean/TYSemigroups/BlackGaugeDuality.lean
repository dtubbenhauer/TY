import TYSemigroups.BlackGaugeOnSums
import TYSemigroups.BlackGradedMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Black duals for normalized monoid cocycles (§2F)

In the full additive category a candidate for a dual may be any finite sum.
For a unit label the two structure morphisms have the coefficients in (2F.2). -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Duality
noncomputable section
variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
  (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
local notation "T" => Line.semigroupal ω hω
local notation "U" => Line.unitData ω hω hn

def epsilon (g : Sˣ) : kˣ := ω g ↑g⁻¹ g

include hω hn in
theorem epsilon_inv (g : Sˣ) : epsilon ω g⁻¹ = (epsilon ω g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := hω (g : S) (↑(g⁻¹) : S) (g : S) ↑(g⁻¹)
  simpa [epsilon, hn.1, hn.2.1, hn.2.2, mul_comm] using h

local notation "V" => Space S k
local notation "Z" => BlackGraded.semigroupal ω hω
local notation "L" => Gauge.single (k := k)

section
local notation "H" => Line.tensor_biadditive ω hω

/-- One cup in the additive graded category, with no additional scalar. -/
def cup (g : Sˣ) :
    letI := monoidal ω hω hn
    𝟙_ V ⟶ L (g : S) ⊗ L (↑g⁻¹ : S) := by
  letI := monoidal ω hω hn
  exact fun _ _ => (Line.unitIso (Units.mul_inv g).symm 1).hom

/-- The cap of (2F.2), with coefficient ω(g,g⁻¹,g)⁻¹. -/
def cap (g : Sˣ) :
    letI := monoidal ω hω hn
    L (↑g⁻¹ : S) ⊗ L (g : S) ⟶ 𝟙_ V := by
  letI := monoidal ω hω hn
  exact fun _ _ => (Line.unitIso (Units.inv_mul g) (epsilon ω g)⁻¹).hom

private theorem sum_pair {B : Type*} [AddCommMonoid B] (s t : S) :
    letI := monoidal ω hω hn
    ∀ f : (L s ⊗ L t).ι → B, (∑ i, f i) = f (.unit,.unit) := by
  intro f
  change (∑ i : PUnit × PUnit, f i) = _
  simp [Fintype.sum_prod_type]

/- Both snake equations are equations of maps on the one-summand objects. -/
def exactPair (g : Sˣ) :
    letI := monoidal ω hω hn
    ExactPairing (L (g : S)) (L (↑g⁻¹ : S)) := by
  letI := monoidal ω hω hn
  refine ⟨cup ω hω hn g, cap ω hω hn g, ?_, ?_⟩ <;>
    apply Mat_.hom_ext <;> rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩ <;> apply Subtype.ext
  · change (((Z).tensorMap (𝟙 (L (↑g⁻¹ : S))) (cup ω hω hn g) ≫ ((Z).assocIso _ _ _).inv ≫
      (Z).tensorMap (cap ω hω hn g) (𝟙 (L (↑g⁻¹ : S)))) _ _).val =
      (((((U).onSums (H)).right (L (↑g⁻¹ : S))).hom ≫ (((U).onSums (H)).left (L (↑g⁻¹ : S))).inv) _ _).val
    simp [BlackGraded.semigroupal, Semigroupal.onSums, Semigroupal.MatTensor.associator,
      Semigroupal.MatTensor.map, Semigroupal.MatTensor.obj, Diagram.permuteIso, Diagram.permuteMap,
      Semigroupal.UnitData.sumRight, Semigroupal.UnitData.sumLeft, Semigroupal.UnitData.onSums,
      Semigroupal.UnitData.sumUnit, Line.unitData, Line.semigroupal, Line.tensor, Line.unitIso,
      Mat_.comp_apply, Fintype.sum_prod_type, Gauge.single, Mat_.embedding, cup, cap, epsilon]
    erw [sum_pair ω hω hn (g : S) (↑g⁻¹ : S)]
    simp only [Line.scalar_comp, Line.scalar_tensorMap, Line.scalar_id, Subtype.coe_mk, one_mul, mul_one]
    change (epsilon ω g⁻¹ : k)⁻¹ * (epsilon ω g : k)⁻¹ = 1
    rw [epsilon_inv ω hω hn]; simp
  · change (((Z).tensorMap (cup ω hω hn g) (𝟙 (L (g : S))) ≫ ((Z).assocIso _ _ _).hom ≫
      (Z).tensorMap (𝟙 (L (g : S))) (cap ω hω hn g)) _ _).val =
      (((((U).onSums (H)).left (L (g : S))).hom ≫ (((U).onSums (H)).right (L (g : S))).inv) _ _).val
    simp [BlackGraded.semigroupal, Semigroupal.onSums, Semigroupal.MatTensor.associator,
      Semigroupal.MatTensor.map, Semigroupal.MatTensor.obj, Diagram.permuteIso, Diagram.permuteMap,
      Semigroupal.UnitData.sumRight, Semigroupal.UnitData.sumLeft, Semigroupal.UnitData.onSums,
      Semigroupal.UnitData.sumUnit, Line.unitData, Line.semigroupal, Line.tensor, Line.unitIso,
      Mat_.comp_apply, Fintype.sum_prod_type, Gauge.single, Mat_.embedding, cup, cap, epsilon]
    erw [sum_pair ω hω hn (g : S) (↑g⁻¹ : S)]
    simp only [Line.scalar_comp, Line.scalar_tensorMap, Line.scalar_id, Subtype.coe_mk, one_mul, mul_one]
    change (epsilon ω g : k) * (epsilon ω g : k)⁻¹ = 1
    simp

private theorem units_of_product_one [Finite S] {a b : S} (h : a*b=1) : IsUnit a ∧ IsUnit b := by
  constructor
  · apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    apply Function.Surjective.bijective_of_finite
    exact fun y => ⟨b*y, by simp [← mul_assoc, h]⟩
  · apply IsUnit.isUnit_iff_mulRight_bijective.mpr
    apply Function.Surjective.bijective_of_finite
    exact fun y => ⟨y*a, by simp [mul_assoc, h]⟩

/-- A nonunit label has zero coevaluation space with any candidate finite
sum, in either orientation. -/
theorem nonunit_vanishing [Finite S] (s : S) (hs : ¬IsUnit s) (Y : V) :
    letI := monoidal ω hω hn
    Subsingleton (𝟙_ V ⟶ L s ⊗ Y) ∧ Subsingleton (𝟙_ V ⟶ Y ⊗ L s) := by
  letI := monoidal ω hω hn
  constructor <;> constructor <;> intro f g <;> apply Mat_.hom_ext <;> intro i j <;> apply Subtype.ext
  · have h : (1:S) ≠ s*(Y.X j.2).degree := fun he => hs (units_of_product_one he.symm).1
    exact ((f i j).property h).trans ((g i j).property h).symm
  · have h : (1:S) ≠ (Y.X j.1).degree*s := fun he => hs (units_of_product_one he.symm).2
    exact ((f i j).property h).trans ((g i j).property h).symm

theorem nonunit_no_pairing [Finite S] (s : S) (hs : ¬IsUnit s) (Y : V) :
    letI := monoidal ω hω hn
    IsEmpty (ExactPairing (L s) Y) ∧ IsEmpty (ExactPairing Y (L s)) := by
  letI := monoidal ω hω hn
  let X := L s
  have h := nonunit_vanishing ω hω hn s hs Y
  have nz := ((Gauge.one_summand_iff X).mp ⟨inferInstanceAs (Unique PUnit)⟩).1
  letI := nontrivial_of_ne (𝟙 X) 0 nz
  constructor
  · refine ⟨fun p => ?_⟩
    letI : ExactPairing X Y := p
    let e := (Iso.homCongr (λ_ X).symm (Iso.refl X)).trans (tensorRightHomEquiv (𝟙_ V) X Y X)
    exact not_subsingleton (α := X ⟶ X) (e.subsingleton_congr.mpr h.1)
  · refine ⟨fun p => ?_⟩
    letI : ExactPairing Y X := p
    let e := (Iso.homCongr (ρ_ X).symm (Iso.refl X)).trans (tensorLeftHomEquiv (𝟙_ V) Y X X)
    exact not_subsingleton (α := X ⟶ X) (e.subsingleton_congr.mpr h.2)

/-- Proposition 2F.1 for the actual simple in the additive category. -/
theorem line_hasDual_iff [Finite S] (s : S) :
    letI := monoidal ω hω hn
    (Nonempty (HasRightDual (L s)) ∨ Nonempty (HasLeftDual (L s))) ↔ IsUnit s := by
  letI := monoidal ω hω hn
  constructor
  · intro h
    apply Classical.byContradiction
    intro hs
    rcases h with hr | hl
    · obtain ⟨p⟩ := hr
      exact (nonunit_no_pairing ω hω hn s hs p.rightDual).1.false p.exact
    · obtain ⟨p⟩ := hl
      exact (nonunit_no_pairing ω hω hn s hs p.leftDual).2.false p.exact
  · rintro ⟨u,rfl⟩
    refine Or.inl ⟨{rightDual := _, exact := exactPair ω hω hn u}⟩

end
end
end TYSemigroups.BlackGraded.Duality
