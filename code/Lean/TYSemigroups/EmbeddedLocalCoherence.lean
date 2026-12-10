import TYSemigroups.EmbeddedLocalTensor
import TYSemigroups.ErasedMonoidalConstraints
import TYSemigroups.DiagramSemigroupal

/-! The local tensor comparison respects the associator of the actual ambient
diagram words. Before erasure, every structural map just reassociates the
index tuple and identifies equal boundary words. The remaining square is
the previously proved associativity of the vertex contractions. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Semigroupal

/-- Forget the unit of a monoidal category. -/
def ofMonoidal (C : Type*) [Category C] [MonoidalCategory C] : Semigroupal C where
  tensor X Y := X ⊗ Y
  tensorMap f g := f ⊗ g
  tensor_id := MonoidalCategory.tensor_id
  tensor_comp := MonoidalCategory.tensor_comp
  assocIso X Y Z := α_ X Y Z
  assoc_natural := MonoidalCategory.associator_naturality
  pentagon W X Y Z := by simpa only [id_tensorHom, tensorHom_id] using MonoidalCategory.pentagon W X Y Z

/-- Compose two strong semigroupal comparisons. -/
def Comparison.comp {B C D : Type*} [Category B] [Category C] [Category D]
    {P : Semigroupal B} {Q : Semigroupal C} {R : Semigroupal D}
    {F : B ⥤ C} {G : C ⥤ D} (s : P.Comparison Q F) (t : Q.Comparison R G) :
    P.Comparison R (F ⋙ G) where
  μ U V := t.μ (F.obj U) (F.obj V) ≪≫ G.mapIso (s.μ U V)
  natural f g := by
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map]
    rw [Category.assoc, ← G.map_comp, s.natural f g, G.map_comp,
      ← Category.assoc, t.natural, Category.assoc]
  assoc U V W := by
    let l := (s.μ U V).hom
    let r := (s.μ V W).hom
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map, Functor.comp_obj]
    have lc := R.tensor_comp (t.μ (F.obj U) (F.obj V)).hom (𝟙 (G.obj (F.obj W))) (G.map l) (𝟙 _)
    have rc := R.tensor_comp (𝟙 (G.obj (F.obj U))) (t.μ (F.obj V) (F.obj W)).hom (𝟙 _) (G.map r)
    simp only [Category.id_comp] at lc rc
    have ln := (t.natural l (𝟙 (F.obj W))).symm
    have rn := (t.natural (𝟙 (F.obj U)) r).symm
    rw [G.map_id] at ln rn
    rw [lc, rc]
    simp only [Category.assoc]
    rw [← Category.assoc (R.tensorMap (G.map l) (𝟙 _)), ln, Category.assoc,
      ← Category.assoc (R.tensorMap (𝟙 _) (G.map r)), rn, Category.assoc]
    simp only [← G.map_comp]
    rw [s.assoc]
    simp only [G.map_comp, Category.assoc]
    simpa only [Category.assoc] using congrArg
      (fun z => z ≫ G.map (Q.tensorMap (𝟙 (F.obj U)) r) ≫ G.map (s.μ U (P.tensor V W)).hom)
      (t.assoc (F.obj U) (F.obj V) (F.obj W))

end TYSemigroups.Semigroupal

namespace TYSemigroups.Diagram.IdealRelabelling

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A]
    [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)

local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "F" => functor (includeIdeal I) χ τ hτ
local notation "E" => ErasedWord.sumToPositive (I := J) (χ := χ) (τ := τ)

private theorem map_relabel {C B : Type*} [Category C] [Category B] [Preadditive C] [Preadditive B]
    (G : C ⥤ B) [G.Additive] {M N : Mat_ C} (e : M.ι ≃ N.ι) (h : ∀ i, M.X i = N.X (e i)) :
    G.mapMat_.map (relabel e h) =
      relabel (M := G.mapMat_.obj M) (N := G.mapMat_.obj N) e (fun i => congrArg G.obj (h i)) := by
  classical
  apply Mat_.hom_ext
  intro i j
  change G.map (relabel e h i j) = _
  by_cases he : e i = j
  · subst j
    simp [relabel, permuteMap, eqToHom_map]
  · simp [relabel, permuteMap, he]

private theorem positiveComparison_relabel (M N : DiagramSum D₀) :
    (positiveComparison I χ hτ M N).hom = relabel
      (M := sumTensorObj D ((F).mapMat_.obj M) ((F).mapMat_.obj N))
      (N := (F).mapMat_.obj (sumTensorObj D₀ M N)) (Equiv.refl (M.ι × N.ι))
      (fun i => congrArg (Object.mk (R := D)) ((includeIdeal I).append (M.X i.1).word (N.X i.2).word).symm) := rfl

private noncomputable def positiveSemigroupalComparison :
    (additiveSemigroupal D₀).Comparison (additiveSemigroupal D) (F).mapMat_ where
  μ := positiveComparison I χ hτ
  natural := positiveComparison_natural I χ hτ
  assoc U V W := by
    change sumTensorMap D _ _ ≫ _ ≫ (F).mapMat_.map (sumAssociator D₀ U V W).hom =
      (sumAssociator D _ _ _).hom ≫ sumTensorMap D _ _ ≫ _
    simp only [positiveComparison_relabel, sumAssociator_relabel, map_relabel,
      ← relabel_id ((F).mapMat_.obj W), ← relabel_id ((F).mapMat_.obj U), sumTensor_relabel, relabel_comp]
    rfl

private noncomputable def representativeComparison :
    letI := ErasedWord.additiveMonoidalCategory J χ hτ
    (Semigroupal.ofMonoidal _).Comparison (additiveSemigroupal D₀) E := by
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  exact {
    μ := ErasedWord.sumAppendContract J χ τ
    natural := ErasedWord.sumAppendContract_natural J χ τ
    assoc := fun U V W => by
      change sumTensorMap D₀ _ _ ≫ _ ≫ (E).map (α_ U V W).hom = _
      rw [ErasedWord.monoidal_associator_eq J χ hτ]
      exact ErasedWord.sumAppendContract_assoc J χ hτ U V W }

/-- The fully faithful inclusion of local finite-sum diagram words is strong
semigroupal for ambient juxtaposition, even in the absence of a global unit. -/
noncomputable def sumInclusionSemigroupal :
    letI := ErasedWord.additiveMonoidalCategory J χ hτ
    (Semigroupal.ofMonoidal _).Comparison (additiveSemigroupal D) (sumInclusion I χ hτ) :=
  (representativeComparison (A := A) χ hτ).comp (positiveSemigroupalComparison I χ hτ)

/-- Its tensor isomorphism is the relabelling followed by the local boundary
contractions, including factors whose reduced word is empty. -/
theorem sumInclusionSemigroupal_tensor (U V : Mat_ (ErasedWord.Object D₀)) :
    (sumInclusionSemigroupal I χ hτ).μ U V = sumInclusionTensor I χ hτ U V := rfl

/-- On representatives the two composites agree as actual matrices of ambient
diagrams, with the ambient summand-permutation associator on the right. -/
theorem sumInclusionTensor_assoc (U V W : Mat_ (ErasedWord.Object D₀)) :
    sumTensorMap D (sumInclusionTensor I χ hτ U V).hom (𝟙 ((sumInclusion I χ hτ).obj W)) ≫
        (sumInclusionTensor I χ hτ (ErasedWord.sumTensorObj D₀ U V) W).hom ≫
        (sumInclusion I χ hτ).map (ErasedWord.sumAssociator D₀ U V W).hom =
      (sumAssociator D ((sumInclusion I χ hτ).obj U) ((sumInclusion I χ hτ).obj V)
        ((sumInclusion I χ hτ).obj W)).hom ≫
        sumTensorMap D (𝟙 ((sumInclusion I χ hτ).obj U)) (sumInclusionTensor I χ hτ V W).hom ≫
        (sumInclusionTensor I χ hτ U (ErasedWord.sumTensorObj D₀ V W)).hom := by
  letI := ErasedWord.additiveMonoidalCategory J χ hτ
  rw [← ErasedWord.monoidal_associator_eq J χ hτ]
  exact (sumInclusionSemigroupal I χ hτ).assoc U V W

end TYSemigroups.Diagram.IdealRelabelling
