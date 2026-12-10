import TYSemigroups.HopfMonodromy
import TYSemigroups.PivotalDimensionFusion

/-! Proposition 8E.2. Close the monodromy with the actual pivot and local
duality. Transparency is tested on every object of the local additive category. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Hopf
open Braiding ErasedWord ThreeRedTrees PivotalTrace
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (ErasedWord.Object D₀)
local notation "B" => simpleSum J χ (τ := τ)
attribute [local instance] Braiding.reducedMonoidal
noncomputable local instance hopfRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance hopfPreadditive : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance hopfLinear : MonoidalLinear k C := additiveMonoidalLinear J χ H
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
variable (j : LocalPivotalStructure χ (τ := τ) hn.out)
local notation "lc" => localRestrictionEquiv I χ (commutative_of_braiding I χ H c) c
local notation "p" => parametersOfDiagram I χ H c
local notation "d" => Pivotal.redDimension (localPivotalEquiv χ H j) τ

/-- Unnormalized local Hopf closure. Its boundary is the local tensor unit,
even when the ambient labels form a semigroup without a global unit. -/
noncomputable def link (X Y : C) : 𝟙_ C ⟶ 𝟙_ C :=
  right (j.val.app (X ⊗ Y)) (monodromy I χ c X Y)

private theorem dim_black (a : A) : right (j.val.app (B (some a))) (𝟙 _) = (1 : k) • 𝟙 _ :=
  (localPivotal_dimensions χ H j (some a)).1

private theorem dim_red : right (j.val.app (B none)) (𝟙 _) = d • 𝟙 _ :=
  (localPivotal_dimensions χ H j none).1

theorem link_black_black (a b : A) : link I χ c j (B (some a)) (B (some b)) = 𝟙 _ := by
  rw [link, black_black]
  exact (right_tensor_dimension j _ _ _ _ (dim_black χ j a) (dim_black χ j b)).trans (by simp)

theorem link_black_red (a : A) : link I χ c j (B (some a)) (B none) =
    (d * χ.value a a) • 𝟙 _ := by
  rw [link, black_red]
  change rightLinear (R := k) (j.val.app (B (some a) ⊗ B none)) _ = _
  rw [map_smul]
  change χ.value a a • right (j.val.app (B (some a) ⊗ B none)) (𝟙 _) = _
  exact (congrArg (fun f => χ.value a a • f)
    (right_tensor_dimension j _ _ _ _ (dim_black χ j a) (dim_red χ j))).trans
      (by rw [one_mul, smul_smul, mul_comm (χ.value a a) d])

theorem link_red_black (a : A) : link I χ c j (B none) (B (some a)) =
    (d * χ.value a a) • 𝟙 _ := by
  rw [link, red_black]
  change rightLinear (R := k) (j.val.app (B none ⊗ B (some a))) _ = _
  rw [map_smul]
  change χ.value a a • right (j.val.app (B none ⊗ B (some a))) (𝟙 _) = _
  exact (congrArg (fun f => χ.value a a • f)
    (right_tensor_dimension j _ _ _ _ (dim_red χ j) (dim_black χ j a))).trans
      (by rw [mul_one, smul_smul, mul_comm (χ.value a a) d])

/-- Cutting the categorical closure at the channel yields the actual black
identity by vertex cancellation. -/
theorem trace_channel (a : A) :
    right (j.val.app (B none ⊗ B none)) (simpleFusionP J χ none none (redChannels a) ≫
      simpleFusionI J χ none none (redChannels a)) = 𝟙 (𝟙_ C) := by
  let o : outputs J none none := redChannels a
  let P := simpleFusionP J χ (τ := τ) none none o
  let i := simpleFusionI J χ (τ := τ) none none o
  change right _ (P ≫ i) = _
  refine (right_cyclic (j.val.app (B none ⊗ B none)) (j.val.app (B o.val)) P i (j.val.hom.naturality P)).trans ?_
  rw [show i ≫ P = 𝟙 _ from simpleFusion_cancel J χ none none o]
  exact (dim_black χ j a).trans (one_smul k _)

theorem link_red_red : link I χ c j (B none) (B none) =
    (((p).β : k)^2 * ∑ a : A, χ.value a a) • 𝟙 _ := by
  rw [link, red_red]
  let tr := rightLinear (R := k) (j.val.app (B none ⊗ B none))
  change tr _ = _
  have h (a : A) : tr (simpleFusionP J χ none none (redChannels a) ≫
      simpleFusionI J χ none none (redChannels a)) = 𝟙 _ := trace_channel χ j a
  rw [map_smul, map_sum]
  simp only [map_smul, h, ← Finset.sum_smul, smul_smul]

include c hn in
/-- The diagonal is a character in the braided case; orthogonality decides the sum
over the original field. -/
theorem diagonal_sum [Decidable (∀ a : A, χ.value a a = 1)] :
    (∑ a : A, χ.value a a) = if ∀ a : A, χ.value a a = 1 then (Fintype.card A : k) else 0 := by
  classical
  obtain ⟨b, hb, _⟩ := χ.existsUnique_characteristicLabel (exponent_two_of_braiding I χ H c)
    (show (Fintype.card A : k) ≠ 0 by intro h; simpa [h] using hn.out)
  by_cases alt : ∀ a : A, χ.value a a = 1
  · simp [alt]
  · have ne : b ≠ 1 := by
      rintro rfl
      exact alt (fun a => (hb a).symm.trans (χ.value_one_left a))
    rw [if_neg alt, ← (χ.character_sum b).trans (if_neg ne)]
    exact Finset.sum_congr rfl (fun a _ => (hb a).symm)

theorem link_red_red_alternating [Decidable (∀ a : A, χ.value a a = 1)] :
    link I χ c j (B none) (B none) =
      (if ∀ a : A, χ.value a a = 1 then ((p).β : k)^2 * Fintype.card A else 0) • 𝟙 _ := by
  rw [link_red_red, diagonal_sum I χ c, mul_ite, mul_zero]

/-- The naturality needed to pass from simple test objects to every word
and every finite direct sum. -/
theorem monodromy_natural_right (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ monodromy I χ c X Z = monodromy I χ c X Y ≫ X ◁ f := by
  simp only [monodromy, ← Category.assoc]
  rw [(lc).braiding_naturality_right X f, Category.assoc, (lc).braiding_naturality_left f X,
    Category.assoc]

theorem transparent_iff_simple (X : C) :
    (∀ Y : C, monodromy I χ c X Y = 𝟙 _) ↔ (∀ t : Option A, monodromy I χ c X (B t) = 𝟙 _) := by
  refine ⟨fun h t => h _, fun h Y => ?_⟩
  apply Pivotal.Resolution.ext_map (F := tensorLeft X) (ambientSimpleResolution J χ H)
  intro i
  change X ◁ _ ≫ monodromy I χ c X Y = _ ≫ 𝟙 _
  rw [monodromy_natural_right, h, Category.id_comp, Category.comp_id]
  rfl

/-- A black label is transparent iff its self-pairing is one. Necessity
only uses the red test object; sufficiency covers arbitrary local sums. -/
theorem black_transparent_iff (a : A) :
    (∀ Y : C, monodromy I χ c (B (some a)) Y = 𝟙 _) ↔ χ.value a a = 1 := by
  rw [transparent_iff_simple]
  constructor
  · intro h
    have hred := h none
    rw [black_red] at hred
    let o : outputs J (some a) none := ⟨none, by simp [outputs, FusionRules.simple]⟩
    let i := simpleFusionI J χ (τ := τ) (some a) none o
    let P := simpleFusionP J χ (τ := τ) (some a) none o
    apply simple_scalar_faithful χ (τ := τ) none
    have h' := congrArg (fun f => i ≫ f ≫ P) hred
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp] at h'
    have cancel : i ≫ P = 𝟙 _ := simpleFusion_cancel J χ (some a) none o
    simpa only [cancel, one_smul] using h'
  · rintro h (_ | b)
    · rw [black_red, h, one_smul]
    · exact black_black I χ c a b

/-- Triviality of monodromy is symmetric, by cancellation of the crossing. -/
theorem monodromy_id_comm (X Y : C) :
    monodromy I χ c X Y = 𝟙 _ ↔ monodromy I χ c Y X = 𝟙 _ := by
  suffices h : ∀ U V : C, monodromy I χ c U V = 𝟙 _ → monodromy I χ c V U = 𝟙 _ from
    ⟨h X Y, h Y X⟩
  intro U V h
  apply (cancel_epi (((lc).braiding U V).hom)).mp
  change _ ≫ _ ≫ _ = _ ≫ 𝟙 _
  rw [← Category.assoc, show ((lc).braiding U V).hom ≫ ((lc).braiding V U).hom = 𝟙 _ from h,
    Category.id_comp, Category.comp_id]

/-- The red test also detects the identity-channel coefficient. This includes the
one-channel case and distinguishes the two degenerate examples of §8G. -/
theorem red_transparent_iff :
    (∀ Y : C, monodromy I χ c (B none) Y = 𝟙 _) ↔
      (∀ a : A, χ.value a a = 1) ∧ ((p).β : k)^2 = 1 := by
  constructor
  · intro ht
    have alt (a : A) : χ.value a a = 1 := by
      apply (black_transparent_iff I χ c a).mp
      apply (transparent_iff_simple I χ c _).mpr
      rintro (_ | b)
      · exact (monodromy_id_comm I χ c _ _).mpr (ht _)
      · exact black_black I χ c a b
    refine ⟨alt, ?_⟩
    let o : outputs J none none := redChannels 1
    let i := simpleFusionI J χ (τ := τ) none none o
    let P := simpleFusionP J χ (τ := τ) none none o
    have h := monodromy_on_split I χ c none none o
    change i ≫ _ = ((((p).β / (p).q ((J).retraction 1) : kˣ) : k) *
      (((p).β / (p).q ((J).retraction 1) : kˣ) : k)) • i at h
    rw [ht, Category.comp_id, show (J).retraction (1 : A) = 1 from (J).retraction_incl 1, (p).toRefinement.q_one, div_one, ← pow_two] at h
    have e := congrArg (fun f => f ≫ P) h.symm
    have can : i ≫ P = 𝟙 _ := simpleFusion_cancel J χ none none o
    apply simple_scalar_faithful χ (τ := τ) (some 1)
    simpa only [Linear.smul_comp, can, one_smul] using e
  · rintro ⟨alt, beta⟩
    apply (transparent_iff_simple I χ c _).mpr
    rintro (_ | a)
    · rw [red_red, beta, one_smul]
      simp only [alt, one_smul]
      exact ((redChannels (I := J)).sum_comp (fun o => simpleFusionP J χ none none o ≫
        simpleFusionI J χ none none o)).trans (simpleFusion_complete J χ none none)
    · rw [red_black, alt, one_smul]

end TYSemigroups.Diagram.Hopf
