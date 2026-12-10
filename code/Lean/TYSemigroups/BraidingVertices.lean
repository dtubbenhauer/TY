import TYSemigroups.BraidingClassification

/-! Read the normal crossing in the presented Hom-space. On an incoming
splitting it acts by the prescribed scalar and the oppositely ordered
splitting. Composing with projections gives the full diagram formula. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D
local notation "E" => treeBasisSemigroupalEquivalence I χ H
local notation "B" => fixedBlockFunctor I χ τ H
local notation "T" => channelSemigroupal I χ H
local notation "M₀" => Mat_.embedding (Object D)
local notation "μ" => sumTensorComparison I χ H
local notation "θ" => fixedTensorIso I χ H
local notation "terms" => sumTerms I χ H
attribute [local instance] CombFamily.finiteIndex

private theorem summand_square (c : (T).Crossing) (M N : DiagramSum D) (i : M.ι) (j : N.ι) :
    (θ (M.X i) (N.X j)).hom ≫ (B).map (X := (sumTensorObj D M N).X (i,j))
      (Y := (sumTensorObj D N M).X (j,i)) ((((E).pullCrossing c).app M N).hom (i,j) (j,i)) =
    (c.app ((B).obj (M.X i)) ((B).obj (N.X j))).hom ≫ (θ (N.X j) (M.X i)).hom := by
  let f := (((E).pullCrossing c).app M N).hom
  have law : (μ M N).hom ≫ (additiveEvaluation I χ τ H).map f =
      (c.app _ _).hom ≫ (μ N M).hom := (E).pull_app c M N
  have nat := c.natural (biproduct.ι (terms M) i) (biproduct.ι (terms N) j)
  change familyTensorMap I _ _ ≫ (c.app _ _).hom =
    (c.app _ _).hom ≫ familyTensorMap I _ _ at nat
  erw [← additiveEvaluation_component I χ τ H f (i,j) (j,i), ← Category.assoc,
    ← sumTensorComparison_ι I χ H M N i j, Category.assoc, reassoc_of% law, sumTensorComparison_π I χ H N M j i,
    ← Category.assoc, nat, Category.assoc, ← Category.assoc (familyTensorMap I _ _),
    ← familyTensorMap_comp, biproduct.ι_π_self, biproduct.ι_π_self, familyTensorMap_id, Category.id_comp]

/-- The actual crossing between two singleton sums, read as a morphism
between their two-letter boundaries in the original quotient. -/
noncomputable def crossingAt (c : (P).Braiding) (x y : Option S) :
    Hom D ((Word.one x).append (.one y)) ((Word.one y).append (.one x)) :=
  (c.app ((M₀).obj ⟨.one x⟩) ((M₀).obj ⟨.one y⟩)).hom (.unit,.unit) (.unit,.unit)

private def strandsCopy {x y t : Option S} (h : t ∈ outputs I x y) :
    TensorChannel I (.one x) (.one y) t := ⟨x,y,.leaf _,.leaf _,h⟩

private theorem graft_column (U V : Word S) (t : Option S) (c : TensorChannel I U V t) :
    strandColumn I χ H (U.append V) t (compQ D
      (ofRaw D (.incl c.leftRoot c.rightRoot ⟨t,c.allowed⟩))
      (tensorQ D ((fixedComb D).J (U := U) c.leftTree) ((fixedComb D).J (U := V) c.rightTree))) =
    (θ ⟨U⟩ ⟨V⟩).hom t (Pi.basisFun k _ c) := by
  classical
  rw [← realize_tensorComparison I χ H U V t c, strandColumn_realize]
  change _ = Finsupp.linearEquivFunOnFinite k k _ (tensorComparison I χ H U V t
    ((Finsupp.linearEquivFunOnFinite k k _).symm _))
  rw [Pi.basisFun_apply, Finsupp.linearEquivFunOnFinite_symm_single]
  rfl

private theorem vertexColumn {x y t : Option S} (h : t ∈ outputs I x y) :
    (θ ⟨.one x⟩ ⟨.one y⟩).hom t (Pi.basisFun k (TensorChannel I (.one x) (.one y) t) (strandsCopy I h)) =
      strandColumn I χ H _ t (ofRaw D (.incl x y ⟨t,h⟩)) := by
  erw [← graft_column I χ H (.one x) (.one y) t (strandsCopy I h)]
  apply congrArg
  change compQ D (ofRaw D (.incl x y ⟨t,h⟩)) (tensorQ D
    (ofRaw D (.id (.one x))) (ofRaw D (.id (.one y)))) = _
  have tid : ofRaw D ((Raw.id (.one x)).tensor (Raw.id (.one y))) =
      ofRaw D (.id ((Word.one x).append (.one y))) := law_eq D (.tensor_id _ _)
  rw [tensorQ_ofRaw, tid, compQ_id_right]

/-- Crossing a fusion inclusion in the actual quotient, for any braiding. -/
theorem crossing_split (c : (P).Braiding) (hc : ∀ s t : S, s*t=t*s) {x y t : Option S}
    (h : t ∈ outputs I x y) :
    compQ D (ofRaw D (.incl x y ⟨t,h⟩)) (crossingAt I χ c x y) =
      ((diagramCoefficients I χ H c).value I x y t : k) • ofRaw D (.incl y x ⟨t,swapAllowed I hc h⟩) := by
  let b := (E).braidingEquiv.symm c
  let d := coordinates I χ H b.toCrossing
  have wr : weightedCrossing I hc (d.weights I) = b.toCrossing := by
    have eq : d.weights I = crossingWeights I b.toCrossing :=
      (Coefficients.weightsEquiv I).apply_symm_apply _
    rw [eq]
    exact (crossingEquiv I hc).symm_apply_apply _
  let M := (M₀).obj (⟨.one x⟩ : Object D)
  let N := (M₀).obj (⟨.one y⟩ : Object D)
  have sq := summand_square I χ H b.toCrossing M N .unit .unit
  let v := Pi.basisFun k _ (strandsCopy I h)
  have same : (E).pullCrossing b.toCrossing = c.toCrossing :=
    congrArg Semigroupal.Braiding.toCrossing ((E).braidingEquiv.apply_symm_apply c)
  rw [same] at sq
  have e := DFunLike.congr_fun (congrFun sq t) v
  change (fixedTreeEvaluation I χ τ H _ _ (crossingAt I χ c x y) t)
    ((θ ⟨.one x⟩ ⟨.one y⟩).hom t v) =
    (θ ⟨.one y⟩ ⟨.one x⟩).hom t ((b.app ((B).obj ⟨.one x⟩) ((B).obj ⟨.one y⟩)).hom t v) at e
  have col : (b.app ((B).obj ⟨.one x⟩) ((B).obj ⟨.one y⟩)).hom t v =
      (d.value I x y t : k) • Pi.basisFun k _ (strandsCopy I (swapAllowed I hc h)) := by
    change (b.toCrossing.app ((B).obj ⟨.one x⟩) ((B).obj ⟨.one y⟩)).hom t v = _
    rw [← wr]
    exact weightedMap_col I hc (d.weights I) (X := (B).obj ⟨.one x⟩) (Y := (B).obj ⟨.one y⟩) (strandsCopy I h)
  rw [col, map_smul] at e
  dsimp only [v] at e
  rw [vertexColumn I χ H h] at e
  have last := vertexColumn I χ H (swapAllowed I hc h)
  apply strandColumn_injective I χ H _ t
  rw [strandColumn_post, map_smul]
  exact e.trans (congrArg (fun z => (d.value I x y t : k) • z) last)

/-- The projector expansion of the crossing itself, using the original
fusion projections and splitting inclusions of the presented category. -/
theorem crossing_expansion (c : (P).Braiding) (hc : ∀ s t : S, s*t=t*s) (x y : Option S) :
    crossingAt I χ c x y = ∑ t : outputs I x y, ((diagramCoefficients I χ H c).value I x y t : k) •
      compQ D (ofRaw D (.proj x y t)) (ofRaw D (.incl y x ⟨t,swapAllowed I hc t.2⟩)) := by
  calc
    _ = compQ D (∑ t : outputs I x y, compQ D (ofRaw D (.proj x y t)) (ofRaw D (.incl x y t)))
          (crossingAt I χ c x y) := by rw [vertex_complete,compQ_id_left]
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro t _
      rw [compQ_assoc, crossing_split I χ H c hc, map_smul]

end TYSemigroups.Diagram.Braiding
