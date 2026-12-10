import TYSemigroups.BlackGaugeDuality

/-! Extend the normalized black duality to finite sums, including the empty
sum. The matrix snakes use the two snakes on each homogeneous line. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.Semigroupal.UnitData
noncomputable section
open TYSemigroups.Diagram
private class Chosen (C : Type*) [Category C] [Preadditive C] where
  tensor : Semigroupal C
  additive : tensor.Biadditive
  unit : tensor.UnitData
variable {C : Type*} [Category C] [Preadditive C] [chosen : Chosen C]
local notation "T" => chosen.tensor
local instance lineMonoidal : MonoidalCategory C := chosen.unit.monoidal
local instance sumsMonoidal : MonoidalCategory (Mat_ C) := (chosen.unit.onSums chosen.additive).monoidal
variable {ι : Type} [Fintype ι] (X Y : ι → C) (P : ∀ i, ExactPairing (X i) (Y i))
private abbrev tuple (X : ι → C) : Mat_ C := ⟨ι, X⟩
/-- On two unequal summands the cup is zero. -/
private def sumCup : 𝟙_ (Mat_ C) ⟶ MatTensor.obj T (tuple X) (tuple Y) := by
  classical
  exact fun _ ij => if h : ij.1 = ij.2 then
    (P ij.1).coevaluation' ≫ eqToHom (congrArg (fun j => X ij.1 ⊗ Y j) h) else 0

/-- The contraction of a finite sum pairs only equal summands. -/
private def sumCap : MatTensor.obj T (tuple Y) (tuple X) ⟶ 𝟙_ (Mat_ C) := by
  classical
  exact fun ij _ => if h : ij.1 = ij.2 then
    eqToHom (congrArg (fun j => Y ij.1 ⊗ X j) h.symm) ≫ (P ij.1).evaluation' else 0

private lemma word_tensor_zero_right {X Y V W : C} (f : X ⟶ Y) :
    f ⊗ (0 : V ⟶ W) = 0 := chosen.additive.zero_right f
private lemma word_tensor_zero_left {X Y V W : C} (g : V ⟶ W) :
    (0 : X ⟶ Y) ⊗ g = 0 := chosen.additive.zero_left g

private lemma assoc_entry_post {L M N Z : Mat_ C}
    (f : L ⊗ (M ⊗ N) ⟶ Z) (i j k l) :
    ((α_ L M N).hom ≫ f) ((i,j),k) l =
      (α_ (L.X i) (M.X j) (N.X k)).hom ≫ f (i,(j,k)) l := by
  apply permuteMap_post
private lemma assoc_inv_entry_post {L M N Z : Mat_ C}
    (f : (L ⊗ M) ⊗ N ⟶ Z) (i j k l) :
    ((α_ L M N).inv ≫ f) (i,(j,k)) l =
      (α_ (L.X i) (M.X j) (N.X k)).inv ≫ f ((i,j),k) l := by
  change (permuteMap _ _ ≫ f) _ _ = _
  rw [permuteMap_post]
  simp
  rfl

private lemma unitorLR (M : Mat_ C) (i j : M.ι) :
    ((λ_ M).hom ≫ (ρ_ M).inv) (PUnit.unit,i) (j,PUnit.unit) =
      (λ_ (M.X i)).hom ≫ (𝟙 M) i j ≫ (ρ_ (M.X j)).inv := by
  classical
  change (permuteMap _ _ ≫ (chosen.unit.sumRight M).inv) _ _ = _
  rw [permuteMap_post]
  by_cases hij : i = j
  · subst j
    simp [UnitData.sumRight, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap]
    rfl
  · have hpair : (i, PUnit.unit.{1}) ≠ (j, PUnit.unit.{1}) := fun h => hij (congrArg Prod.fst h)
    simp [UnitData.sumRight, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap, Mat_.id_apply_of_ne M i j hij, hij, hpair]

private lemma unitorRL (M : Mat_ C) (i j : M.ι) :
    ((ρ_ M).hom ≫ (λ_ M).inv) (i,PUnit.unit) (PUnit.unit,j) =
      (ρ_ (M.X i)).hom ≫ (𝟙 M) i j ≫ (λ_ (M.X j)).inv := by
  classical
  change (permuteMap _ _ ≫ (chosen.unit.sumLeft M).inv) _ _ = _
  rw [permuteMap_post]
  by_cases hij : i = j
  · subst j
    simp [UnitData.sumLeft, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap]
    rfl
  · have hpair : (PUnit.unit.{1}, i) ≠ (PUnit.unit.{1}, j) := fun h => hij (congrArg Prod.snd h)
    simp [UnitData.sumLeft, permuteIso, permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap, Mat_.id_apply_of_ne M i j hij, hij, hpair]

local notation "cup" => sumCup X Y P
local notation "cap" => sumCap X Y P

private theorem sumSnakeX :
    cup ▷ tuple X ≫ (α_ (tuple X) (tuple Y) (tuple X)).hom ≫ tuple X ◁ cap =
      (λ_ (tuple X)).hom ≫ (ρ_ (tuple X)).inv := by
  classical
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,i⟩ ⟨j,⟨⟩⟩
  rw [unitorLR (C := C), Mat_.comp_apply]
  erw [Finset.sum_eq_single (((i,i),i) : ((tuple X ⊗ tuple Y) ⊗ tuple X).ι)]
  · rw [assoc_entry_post (C := C)]
    change (cup PUnit.unit (i,i) ⊗ (𝟙 (tuple X)) i i) ≫ _ ≫
        ((𝟙 (tuple X)) i j ⊗ cap (i,i) PUnit.unit) = _
    by_cases h : i = j
    · subst j
      simpa only [sumCup, sumCap, dif_pos rfl, eqToHom_refl, Category.comp_id,
        Category.id_comp, Mat_.id_apply_self, id_tensorHom, tensorHom_id] using
        (P i).evaluation_coevaluation'
    · simp [Mat_.id_apply_of_ne (tuple X) i j h, word_tensor_zero_left]
  · rintro ⟨⟨a,b⟩,c⟩ _ hne
    rw [assoc_entry_post (C := C)]
    change (cup PUnit.unit (a,b) ⊗ (𝟙 (tuple X)) i c) ≫ _ ≫
        ((𝟙 (tuple X)) a j ⊗ cap (b,c) PUnit.unit) = 0
    by_cases hic : i = c
    · subst c
      by_cases hab : a = b
      · subst b
        have hai : a ≠ i := by rintro rfl; exact hne rfl
        simp [sumCap, hai, word_tensor_zero_right]
      · simp [-tensorHom_id, sumCup, hab, word_tensor_zero_left]
    · simp [Mat_.id_apply_of_ne (tuple X) i c hic, word_tensor_zero_right]
  · simp

private theorem sumSnakeY :
    tuple Y ◁ cup ≫ (α_ (tuple Y) (tuple X) (tuple Y)).inv ≫ cap ▷ tuple Y =
      (ρ_ (tuple Y)).hom ≫ (λ_ (tuple Y)).inv := by
  classical
  apply Mat_.hom_ext
  rintro ⟨i,⟨⟩⟩ ⟨⟨⟩,j⟩
  rw [unitorRL (C := C), Mat_.comp_apply]
  erw [Finset.sum_eq_single ((i,(i,i)) : (tuple Y ⊗ (tuple X ⊗ tuple Y)).ι)]
  · rw [assoc_inv_entry_post (C := C)]
    change ((𝟙 (tuple Y)) i i ⊗ cup PUnit.unit (i,i)) ≫ _ ≫
        (cap (i,i) PUnit.unit ⊗ (𝟙 (tuple Y)) i j) = _
    by_cases h : i = j
    · subst j
      simpa only [sumCup, sumCap, dif_pos rfl, eqToHom_refl, Category.comp_id,
        Category.id_comp, Mat_.id_apply_self, id_tensorHom, tensorHom_id] using
        (P i).coevaluation_evaluation'
    · simp [Mat_.id_apply_of_ne (tuple Y) i j h, word_tensor_zero_right]
  · rintro ⟨a,b,c⟩ _ hne
    rw [assoc_inv_entry_post (C := C)]
    change ((𝟙 (tuple Y)) i a ⊗ cup PUnit.unit (b,c)) ≫ _ ≫
        (cap (a,b) PUnit.unit ⊗ (𝟙 (tuple Y)) c j) = 0
    by_cases hia : i = a
    · subst a
      by_cases hbc : b = c
      · subst c
        have hib : i ≠ b := by rintro rfl; exact hne rfl
        simp [sumCap, hib, word_tensor_zero_left]
      · simp [-id_tensorHom, sumCup, hbc, word_tensor_zero_right]
    · simp [Mat_.id_apply_of_ne (tuple Y) i a hia, word_tensor_zero_left]
  · simp


/-- Diagonal exact pairings on finite biproducts over a biadditive tensor. -/
private def chosenSumExactPairing : ExactPairing (tuple X) (tuple Y) :=
  ⟨sumCup X Y P, sumCap X Y P,
    sumSnakeY X Y P, sumSnakeX X Y P⟩

/-- Additive completion preserves exact pairings. Its cup and cap pair each
summand only with its own dual. -/
def sumExactPairing (K : Semigroupal C) (B : K.Biadditive) (U : K.UnitData)
    {η : Type} [Fintype η] (M N : η → C) (E : letI := U.monoidal
      ∀ i, ExactPairing (M i) (N i)) :
    letI := (U.onSums B).monoidal
    ExactPairing (Mat_.mk η M) (Mat_.mk η N) := by
  letI : Chosen C := ⟨K,B,U⟩
  exact chosenSumExactPairing M N E

end
end TYSemigroups.Semigroupal.UnitData

namespace TYSemigroups.BlackGraded.Duality
noncomputable section
variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
  (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
local notation "T" => Line.semigroupal ω hω
local notation "B" => Line.tensor_biadditive ω hω
local notation "U" => Line.unitData ω hω hn
local notation "V" => Space S k

private def homogeneousPair (g : Sˣ) :
    letI := (U).monoidal
    ExactPairing (⟨(g:S)⟩ : Line S k) ⟨(↑g⁻¹ : S)⟩ := by
  letI := (U).monoidal
  refine ⟨(Line.unitIso (Units.mul_inv g).symm 1).hom,
    (Line.unitIso (Units.inv_mul g) (epsilon ω g)⁻¹).hom, ?_, ?_⟩ <;> apply Subtype.ext
  · change (1*1:k) * (↑((epsilon ω g⁻¹)⁻¹) * (↑((epsilon ω g)⁻¹)*1)) = 1*1
    rw [epsilon_inv ω hω hn]; simp
  · change (1*1:k) * (↑(epsilon ω g) * (1*↑((epsilon ω g)⁻¹))) = 1*1
    simp

/-- The two actual duals of every finite sum supported on the unit group,
including the zero sum. Both use the inverse degrees in the same summand order. -/
def unitSupportedDuals (M : V) (h : ∀ i, IsUnit (M.X i).degree) :
    letI := monoidal ω hω hn
    HasRightDual M × HasLeftDual M := by
  letI := monoidal ω hω hn
  let g (i : M.ι) : Sˣ := (h i).unit
  let Y (i : M.ι) : Line S k := ⟨↑(g i)⁻¹⟩
  have hM (i : M.ι) : M.X i = (⟨(g i : S)⟩ : Line S k) :=
    Line.ext ((h i).unit_spec.symm)
  letI := (U).monoidal
  let H₁ (i : M.ι) : ExactPairing (M.X i) (Y i) := by
    rw [hM]
    exact homogeneousPair ω hω hn (g i)
  let H₂ (i : M.ι) : ExactPairing (Y i) (M.X i) := by
    rw [hM]
    exact homogeneousPair ω hω hn (g i)⁻¹
  exact ⟨{rightDual := Mat_.mk M.ι Y, exact := Semigroupal.UnitData.sumExactPairing T B U M.X Y H₁},
         {leftDual := Mat_.mk M.ι Y, exact := Semigroupal.UnitData.sumExactPairing T B U Y M.X H₂}⟩

/-- The full finite additive category is rigid precisely when every degree
is invertible. -/
theorem rigid_iff [Finite S] :
    letI := monoidal ω hω hn
    Nonempty (RigidCategory V) ↔ ∀ s : S, IsUnit s := by
  letI := monoidal ω hω hn
  constructor
  · rintro ⟨h⟩ s
    letI := h
    exact (line_hasDual_iff ω hω hn s).mp (.inl ⟨inferInstance⟩)
  · intro h
    exact ⟨{ rightDual := fun M => (unitSupportedDuals ω hω hn M fun i => h _).1
             leftDual := fun M => (unitSupportedDuals ω hω hn M fun i => h _).2 }⟩

end
end TYSemigroups.BlackGraded.Duality
