import TYSemigroups.TwoRedGauge
import TYSemigroups.EmbeddedLocalCoherence
/-! # Preservation of the monoidal unit vertices in the normal basis -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackAssociator
noncomputable section
variable {C : Type*} [Category C] [MonoidalCategory C]
private theorem unit_left_reduce {U Y Z T : C} (η : U ⟶ 𝟙_ C) (f : Y ⊗ Z ⟶ T) :
    (α_ U Y Z).hom ≫ U ◁ f ≫ (η ▷ T) ≫ (λ_ T).hom =
      ((η ▷ Y) ≫ (λ_ Y).hom) ▷ Z ≫ f := by
  rw [whisker_exchange_assoc, leftUnitor_naturality, ← associator_naturality_left_assoc,
    leftUnitor_tensor_assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, Category.assoc]

private theorem unit_middle_reduce {U Y Z : C} (η : U ⟶ 𝟙_ C) :
    (α_ Y U Z).hom ≫ Y ◁ ((η ▷ Z) ≫ (λ_ Z).hom) =
      (Y ◁ η ≫ (ρ_ Y).hom) ▷ Z := by
  rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

private theorem unit_right_reduce {U Y Z T : C} (η : U ⟶ 𝟙_ C) (f : Y ⊗ Z ⟶ T) :
    (α_ Y Z U).hom ≫ Y ◁ (Z ◁ η ≫ (ρ_ Z).hom) ≫ f =
      (f ▷ U) ≫ T ◁ η ≫ (ρ_ T).hom := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← rightUnitor_tensor_assoc, ← rightUnitor_naturality, ← whisker_exchange_assoc]

variable {G k : Type*} [Group G] [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [HasKernels C]
    (X : G → C) (m : C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [Simple m] [FiniteDimensional k (m ⟶ m)] [HasBiproduct X]
    (v : ∀ a b, X a ⊗ X b ≅ X (a*b)) (L : ∀ a, X a ⊗ m ≅ m) (R : ∀ a, m ⊗ X a ≅ m)
    (sq : m ⊗ m ≅ ⨁ X) (labels : ∀ {a b}, (X a ≅ X b) → a=b) (η : X 1 ≅ 𝟙_ C)
local notation "P" => Semigroupal.ofMonoidal C

/-- At black and red strands the prescribed binary morphisms at the global
unit agree with the categorical unitors under the choice X₁ ≅ 𝟙. -/
structure UnitVertices : Prop where
  blackLeft : ∀ a, (vertex P X v (one_mul a)).hom = η.hom ▷ X a ≫ (λ_ (X a)).hom
  blackRight : ∀ a, (vertex P X v (mul_one a)).hom = X a ◁ η.hom ≫ (ρ_ (X a)).hom
  redLeft : (L 1).hom = η.hom ▷ m ≫ (λ_ m).hom
  redRight : (R 1).hom = m ◁ η.hom ≫ (ρ_ m).hom


/-- The source X₁ is the specified tensor unit up to η. -/
def initialLeft {U : C} (θ : U ≅ 𝟙_ C) (Z : C) : U ⊗ Z ≅ Z :=
  (θ ⊗ Iso.refl Z) ≪≫ λ_ Z

def initialRight {U : C} (θ : U ≅ 𝟙_ C) (Z : C) : Z ⊗ U ≅ Z :=
  (Iso.refl Z ⊗ θ) ≪≫ ρ_ Z

omit [Preadditive C] [HasKernels C] in
private theorem initial_agree {U : C} (θ : U ≅ 𝟙_ C) :
    (initialLeft θ U).hom = (initialRight θ U).hom := by
  apply (cancel_mono θ.hom).mp
  simp only [initialLeft,initialRight,Iso.trans_hom,tensorIso_hom,Iso.refl_hom,tensorHom_id,id_tensorHom,
    Category.assoc]
  rw [← leftUnitor_naturality, ← rightUnitor_naturality, ← whisker_exchange_assoc, unitors_equal]

open scoped Classical in
/-- Choose the unit fusion maps to be the actual categorical unitors.
Outside the two unit rows the original black multiplication is retained. -/
def initialBlack (a b : G) : X a ⊗ X b ≅ X (a*b) :=
  if ha : a=1 then ha ▸ (initialLeft η (X b) ≪≫ eqToIso (congrArg X (one_mul b).symm))
  else if hb : b=1 then hb ▸ (initialRight η (X a) ≪≫ eqToIso (congrArg X (mul_one a).symm))
  else v a b

open scoped Classical in
def initialRedLeft (a : G) : X a ⊗ m ≅ m :=
  if h : a=1 then h ▸ initialLeft η m else L a

open scoped Classical in
def initialRedRight (a : G) : m ⊗ X a ≅ m :=
  if h : a=1 then h ▸ initialRight η m else R a

omit [HasKernels C] [∀ a, Simple (X a)] [Simple m] [Preadditive C] [HasBiproduct X] in
theorem initial_unitVertices : UnitVertices X m (initialBlack X v η) (initialRedLeft X m L η) (initialRedRight X m R η) η := by
  constructor
  · intro a
    simp [vertex, initialBlack, initialLeft]
  · intro a
    by_cases ha : a=1
    · subst a
      simpa [vertex,initialBlack,initialRight] using initial_agree η
    · simp [vertex,initialBlack,ha,initialRight]
  · simp [initialRedLeft,initialLeft]
  · simp [initialRedRight,initialRight]

omit [MonoidalCategory C] [IsAlgClosed k] [HasKernels C] in
private theorem one_of_scaled {U V : C} [Simple V] (f : U ⟶ V) [Epi f] {z : kˣ}
    (h : f = (z:k) • f) : z=1 := by
  have hn : f ≠ 0 := by
    intro hz
    apply id_nonzero V
    apply (cancel_epi f).mp
    simp [hz]
  apply Units.ext
  apply smul_left_injective k hn
  simpa only [Units.val_one,one_smul] using h.symm

variable (hu : UnitVertices X m v L R η)
include hu in
omit [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)] [HasBiproduct X] in
theorem unit_absorption_left (a : G) : absorptionCoefficient (k:=k) P X v m L 1 a = 1 := by
  have h := absorption_change (k:=k) P X v m L (one_mul a)
  rw [hu.blackLeft] at h
  simp only [Semigroupal.ofMonoidal,id_tensorHom,tensorHom_id,hu.redLeft,hu.blackLeft,
    unit_left_reduce] at h
  exact one_of_scaled (((η.hom ▷ X a) ≫ (λ_ (X a)).hom) ▷ m ≫ (L a).hom) h

include hu in
omit [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)] [HasBiproduct X] in
theorem unit_absorption_right (a : G) : absorptionCoefficient (k:=k) P X v m L a 1 = 1 := by
  have h := absorption_change (k:=k) P X v m L (mul_one a)
  rw [hu.blackRight] at h
  simp only [Semigroupal.ofMonoidal,id_tensorHom,tensorHom_id,hu.redLeft,hu.blackRight,
    ← Category.assoc,unit_middle_reduce] at h
  exact one_of_scaled ((X a ◁ η.hom ≫ (ρ_ (X a)).hom) ▷ m ≫ (L a).hom) h
include hu in
omit [Simple m] [FiniteDimensional k (m ⟶ m)] in
theorem unit_rightChannel (x : G) :
    rightChannelCoefficient (k:=k) P X m v R sq labels x 1 = 1 := by
  let f := squareProjection P X m sq x
  haveI pf : IsSplitEpi f := inferInstanceAs (IsSplitEpi (sq.hom ≫ biproduct.π X x))
  haveI : IsSplitEpi (f ▷ X 1) := inferInstanceAs (IsSplitEpi ((tensorRight (X 1)).map f))
  have h := rightChannel_change (k:=k) P X m v R sq labels (mul_one x)
  rw [hu.blackRight, hu.redRight] at h
  simp only [Semigroupal.ofMonoidal,id_tensorHom,tensorHom_id,unit_right_reduce] at h
  exact one_of_scaled ((f ▷ X 1) ≫ X x ◁ η.hom ≫ (ρ_ (X x)).hom) h

include hu in
omit [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)] [HasBiproduct X] in
/-- The first rescaling preserves both sets of black unit morphisms and both
red unit morphisms. -/
theorem unitVertices_absorptionNormalized :
    UnitVertices X m (absorptionNormalizedVertices (k:=k) P X v m L) L R η := by
  constructor
  · intro a
    simpa only [vertex, absorptionNormalizedVertices, scaledVertices, Iso.trans_hom, unit_absorption_left X m v L R η hu, Units.val_one, one_smul]
      using hu.blackLeft a
  · intro a
    simpa only [vertex, absorptionNormalizedVertices, scaledVertices, Iso.trans_hom, unit_absorption_right X m v L R η hu, Units.val_one, one_smul]
      using hu.blackRight a
  · exact hu.redLeft
  · exact hu.redRight

include hu in
omit [Simple m] [FiniteDimensional k (m ⟶ m)] in
/-- The last rescaling, computed with any choice of red square decomposition,
preserves the prescribed right absorption at the unit. -/
theorem unitVertices_normalRightAbsorption :
    UnitVertices X m v L (normalRightAbsorption (k:=k) P X m v R sq labels) η := by
  refine ⟨hu.blackLeft, hu.blackRight, hu.redLeft, ?_⟩
  change (↑(rightChannelCoefficient (k:=k) P X m v R sq labels 1 1)⁻¹ : k) • (R 1).hom = _
  rw [unit_rightChannel X m v L R sq labels η hu, inv_one, Units.val_one, one_smul, hu.redRight]

include hu sq in
/-- Lemma 4B.4 in the monoidal category. The output maps retain the
prescribed left and right unitors while attaining all five normal entries. -/
theorem exists_normalUnitVertices (lin : TensorScalars P k) :
    ∃ (v' : ∀ a b, X a ⊗ X b ≅ X (a*b)) (sq' : m ⊗ m ≅ ⨁ X) (R' : ∀ a, m ⊗ X a ≅ m),
      UnitVertices X m v' L R' η ∧
      (∀ a b c, coefficient (k:=k) P X v' a b c = 1) ∧
      (∀ a b, absorptionCoefficient (k:=k) P X v' m L a b = 1) ∧
      (∀ a b, rightAbsorptionCoefficient (k:=k) P X v' m R' a b = 1) ∧
      (∀ a b, leftChannelCoefficient (k:=k) P X m v' L sq' labels a b = 1) ∧
      (∀ a b, rightChannelCoefficient (k:=k) P X m v' R' sq' labels a b = 1) := by
  let v' := absorptionNormalizedVertices (k:=k) P X v m L
  let sq' := scaledSquare P X m sq (fun c => leftChannelCoefficient (k:=k) P X m v' L sq labels c 1)
  let R' := normalRightAbsorption (k:=k) P X m v' R sq' labels
  have prescribed := unitVertices_normalRightAbsorption (k:=k) X m v' L R sq' labels η
    (unitVertices_absorptionNormalized (k:=k) X m v L R η hu)
  have ho := coefficient_absorptionNormalizedVertices P X v m L lin
  have hL := absorptionCoefficient_normalized P X v m L lin
  have hB := leftChannel_scaledSquare P X m v' L sq labels lin ho hL
  have hE : ∀ a b, rightChannelCoefficient (k:=k) P X m v' R' sq' labels a b = 1 :=
    rightChannel_normalRightAbsorption P X m v' L R sq' labels lin ho hB
  refine ⟨v', sq', R', prescribed, ho, hL, ?_, hB, hE⟩
  intro a b
  have h := pentagon_red_red_black_black P X m v' R' sq' labels lin 1 a b
  rw [hE, hE, hE, show coefficient (k:=k) P X v' 1 a b = 1 from ho _ _ _] at h
  simpa only [mul_one] using h

include v L R sq in
/-- Start with an arbitrary binary fusion basis. Identifying X₁ with the
tensor unit suffices to find a basis with all five normal coefficients and
both left and right unit morphisms. -/
theorem exists_unital_normal_basis (lin : TensorScalars P k) :
    ∃ (v' : ∀ a b, X a ⊗ X b ≅ X (a*b)) (L' : ∀ a, X a ⊗ m ≅ m) (sq' : m ⊗ m ≅ ⨁ X)
      (R' : ∀ a, m ⊗ X a ≅ m), UnitVertices X m v' L' R' η ∧
      (∀ a b c, coefficient (k:=k) P X v' a b c = 1) ∧
      (∀ a b, absorptionCoefficient (k:=k) P X v' m L' a b = 1) ∧
      (∀ a b, rightAbsorptionCoefficient (k:=k) P X v' m R' a b = 1) ∧
      (∀ a b, leftChannelCoefficient (k:=k) P X m v' L' sq' labels a b = 1) ∧
      (∀ a b, rightChannelCoefficient (k:=k) P X m v' R' sq' labels a b = 1) := by
  let L' := initialRedLeft X m L η
  obtain ⟨v',sq',R',h⟩ := exists_normalUnitVertices X m (initialBlack X v η) L'
    (initialRedRight X m R η) sq labels η (initial_unitVertices X m v L R η) lin
  exact ⟨v', L', sq', R', h⟩

end
end TYSemigroups.BlackAssociator
