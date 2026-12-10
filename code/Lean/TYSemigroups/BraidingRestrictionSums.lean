import TYSemigroups.BraidingRestriction
import TYSemigroups.EmbeddedLocalTensor
import TYSemigroups.ErasedMonoidalLinear
import TYSemigroups.PivotalResolution

/-! The restriction equivalence intertwines the existing inclusion on arbitrary
finite sums of local diagram words, with its specified tensor comparison. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "J" => GroupIdeal.whole A
local notation "D₀" => globalRelations J χ τ
local notation "D" => globalRelations I χ τ
local notation "K" => IdealRelabelling.functor (IdealRelabelling.includeIdeal I) χ τ H
local notation "G" => Functor.mapMat_ K
local notation "μ" => IdealRelabelling.positiveComparison I χ H
local notation "M₀" => Mat_.embedding (Object D₀)
local notation "T" => fixedComb D₀
private abbrev localStrand (t : Option A) := (M₀).obj (⟨Word.one t⟩ : Object D₀)
local notation "strand" => localStrand χ (τ := τ)
attribute [local instance] CombFamily.finiteIndex

private noncomputable def wordResolution (X : Object D₀) : Pivotal.Resolution strand ((M₀).obj X) where
  Index := Σ t, (T).Index X.word t
  root i := i.1
  proj i := (M₀).map (X := X) (Y := ⟨.one i.1⟩) ((T).P i.2)
  incl i := (M₀).map (X := ⟨.one i.1⟩) (Y := X) ((T).J i.2)
  complete := by
    rw [Fintype.sum_sigma, ← (M₀).map_id]
    simp_rw [← Functor.map_comp, ← Functor.map_sum]
    exact congrArg (fun f : X ⟶ X => (M₀).map f) ((T).complete X.word)

private noncomputable def sumResolution (M : DiagramSum D₀) : Pivotal.Resolution strand M := by
  let e := Mat_.isoBiproductEmbedding M
  let W i := wordResolution χ (τ := τ) (M.X i)
  let Y := fun i => (M₀).obj (M.X i)
  refine {
    Index := Σ i, (W i).Index
    root := fun i => (W i.1).root i.2
    proj := fun i => e.hom ≫ biproduct.π Y i.1 ≫ (W i.1).proj i.2
    incl := fun i => (W i.1).incl i.2 ≫ biproduct.ι Y i.1 ≫ e.inv
    complete := ?_ }
  rw [Fintype.sum_sigma]
  have re s (i : (W s).Index) :
      (e.hom ≫ biproduct.π Y s ≫ (W s).proj i) ≫ (W s).incl i ≫ biproduct.ι Y s ≫ e.inv =
        e.hom ≫ (biproduct.π Y s ≫ ((W s).proj i ≫ (W s).incl i) ≫ biproduct.ι Y s) ≫ e.inv := by simp
  simp_rw [re]
  have inner (s : M.ι) : (∑ i, e.hom ≫ (biproduct.π Y s ≫ ((W s).proj i ≫ (W s).incl i) ≫ biproduct.ι Y s) ≫ e.inv) =
      e.hom ≫ (biproduct.π Y s ≫ biproduct.ι Y s) ≫ e.inv := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      (W s).complete, Category.id_comp]
  simp_rw [inner]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]

private theorem simple_square (hc : ∀ s t : S, s*t=t*s) (c : (additiveSemigroupal D).Braiding)
    (x y : Option A) :
    (μ (strand x) (strand y)).hom ≫ (G).map (((restrictionEquiv I χ H hc c).app (strand x) (strand y)).hom) =
      (c.app ((G).obj (strand x)) ((G).obj (strand y))).hom ≫ (μ (strand y) (strand x)).hom := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
  classical
  simp only [Mat_.comp_apply]
  change (∑ j : PUnit × PUnit, _) = ∑ j : PUnit × PUnit, _
  rw [Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit), Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit)]
  change ((μ (strand x) (strand y)).hom _ _ ≫ _) = (_ ≫ (μ (strand y) (strand x)).hom _ _)
  simp only [IdealRelabelling.positiveComparison, permuteIso, permuteMap, Equiv.refl_apply,
    dif_pos rfl, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id]
  split_ifs <;> try contradiction
  simpa only [Category.id_comp, Category.comp_id] using include_restricted_crossing I χ H hc c x y

/-- Braidedness of the inclusion on every pair of finite sums. -/
theorem restriction_natural_inclusion (hc : ∀ s t : S, s*t=t*s) (c : (additiveSemigroupal D).Braiding)
    (M N : DiagramSum D₀) :
    (μ M N).hom ≫ (G).map (((restrictionEquiv I χ H hc c).app M N).hom) =
      (c.app ((G).obj M) ((G).obj N)).hom ≫ (μ N M).hom := by
  letI : (G).Additive := ⟨fun {X Y f g} => by
    apply Mat_.hom_ext
    intro i j
    exact ((IdealRelabelling.includeIdeal I).mapHom χ τ H _ _).map_add (f i j) (g i j)⟩
  let b := restrictionEquiv I χ H hc c
  let X := sumResolution χ (τ := τ) M
  let Y := sumResolution χ (τ := τ) N
  let L := (μ M N).hom ≫ (G).map (b.app M N).hom
  let R := (c.app ((G).obj M) ((G).obj N)).hom ≫ (μ N M).hom
  have test (i : X.Index) (j : Y.Index) :
      sumTensorMap D ((G).map (X.incl i)) ((G).map (Y.incl j)) ≫ L =
      sumTensorMap D ((G).map (X.incl i)) ((G).map (Y.incl j)) ≫ R := by
    let f := X.incl i
    let g := Y.incl j
    have bn : sumTensorMap D₀ f g ≫ (b.app M N).hom =
        (b.app _ _).hom ≫ sumTensorMap D₀ g f := b.natural f g
    have cn : sumTensorMap D ((G).map f) ((G).map g) ≫ (c.app _ _).hom =
        (c.app _ _).hom ≫ sumTensorMap D ((G).map g) ((G).map f) := c.natural _ _
    dsimp only [L, R]
    rw [← Category.assoc, ← IdealRelabelling.positiveComparison_natural, Category.assoc,
      ← Functor.map_comp, bn, Functor.map_comp, ← Category.assoc, simple_square I χ H hc c,
      Category.assoc, IdealRelabelling.positiveComparison_natural, ← Category.assoc, ← cn, Category.assoc]
  have total : ∑ i : X.Index, ∑ j : Y.Index,
      sumTensorMap D ((G).map (X.proj i)) ((G).map (Y.proj j)) ≫
        sumTensorMap D ((G).map (X.incl i)) ((G).map (Y.incl j)) =
      𝟙 (sumTensorObj D ((G).obj M) ((G).obj N)) := by
    simp_rw [← sumTensorMap_comp, ← Functor.map_comp]
    let B := sumTensorBilinear D ((G).obj M) ((G).obj M) ((G).obj N) ((G).obj N)
    change ∑ i, ∑ j, B ((G).map (X.proj i ≫ X.incl i)) ((G).map (Y.proj j ≫ Y.incl j)) = _
    have mx : ∑ i, (G).map (X.proj i ≫ X.incl i) = 𝟙 ((G).obj M) := by
      rw [← Functor.map_sum, X.complete, (G).map_id]
    have my : ∑ j, (G).map (Y.proj j ≫ Y.incl j) = 𝟙 ((G).obj N) := by
      rw [← Functor.map_sum, Y.complete, (G).map_id]
    calc
      _ = B (∑ i, (G).map (X.proj i ≫ X.incl i)) (∑ j, (G).map (Y.proj j ≫ Y.incl j)) := by
        simp only [map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
      _ = _ := by rw [mx,my]; exact sumTensorMap_id D _ _
  change L = R
  calc
    L = (𝟙 _ ≫ L) := (Category.id_comp L).symm
    _ = 𝟙 _ ≫ R := by
      change 𝟙 (sumTensorObj D _ _) ≫ L = 𝟙 (sumTensorObj D _ _) ≫ R
      rw [← total]
      simp only [Preadditive.sum_comp, Category.assoc, test]
    _ = R := Category.id_comp R

end TYSemigroups.Diagram.Braiding
