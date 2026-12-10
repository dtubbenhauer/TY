import TYSemigroups.CompareTensorEquivalence
import TYSemigroups.AdjoinedUnitTensorComparison

/-! # Proposition 3C.9 on the additive diagram categories

The tensor of pairs is the four-summand tensor. Passing from old channel
families to old diagrams uses the old TY evaluation equivalence only.
The forward comparison first sorts the two child labels and then evaluates
the concatenation of the input diagrams. -/

open CategoryTheory
open scoped MonoidalCategory
namespace TYSemigroups.AdjoinedUnit

open Diagram
open scoped AdjoinedUnit
universe u v
variable {A : Type u} {k : Type v} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k)*τ^2=1)

local notation "J" => ideal A
local notation "J₀" => GroupIdeal.whole A
local notation "F" => (split A k)
local notation "E" => CategoryTheory.Functor.asEquivalence (split A k)
private abbrev Vec (k : Type v) [Field k] := ChannelFamily.{u} PUnit.{u+1} k
private abbrev Pairs (A : Type u) (k : Type v) [Field k] :=
  Vec.{u,v} k × ChannelFamily.{u} (Option A) k
local notation "C₀" => Mat_ (ErasedWord.Object (globalRelations J₀ χ τ))
local notation "C₊" => Mat_ (ErasedWord.Object (globalRelations J χ τ))
local notation "G" => ErasedWord.evaluationEquivalence J₀ χ τ H
local notation "K" => ErasedWord.evaluationEquivalence J χ τ H

/-- On coordinate pairs the degree-one term is the tensor of the two new
degrees. Each old degree has its two mixed terms and the old TY tensor. -/
noncomputable def pairMonoidalCategory : MonoidalCategory (Pairs A k) := by
  letI := familyMonoidalCategory J χ H
  exact CompareTensorEquivalence.category E pairTensor pairTensorMap pairTensorMap_id
    pairTensorMap_comp splitTensorIso splitTensorIso_natural

noncomputable def splitMonoidal :
    letI := familyMonoidalCategory J χ H
    letI := pairMonoidalCategory χ H
    (F).Monoidal := by
  letI := familyMonoidalCategory J χ H
  exact CompareTensorEquivalence.forwardMonoidal E pairTensor pairTensorMap pairTensorMap_id
    pairTensorMap_comp splitTensorIso splitTensorIso_natural

theorem split_tensor_map (X Y : ChannelFamily.{u} (Option (WithOne A)) k) :
    letI := familyMonoidalCategory J χ H
    letI := pairMonoidalCategory χ H
    letI := splitMonoidal χ H
    Functor.LaxMonoidal.μ F X Y = (splitTensorIso X Y).hom := by
  letI := familyMonoidalCategory J χ H
  exact CompareTensorEquivalence.forward_tensor E pairTensor pairTensorMap pairTensorMap_id
    pairTensorMap_comp splitTensorIso splitTensorIso_natural X Y

theorem split_unit_map :
    letI := familyMonoidalCategory J χ H
    letI := pairMonoidalCategory χ H
    letI := splitMonoidal χ H
    Functor.LaxMonoidal.ε F = 𝟙 ((F).obj (𝟙_ _)) := by
  letI := familyMonoidalCategory J χ H
  exact CompareTensorEquivalence.forward_unit E pairTensor pairTensorMap pairTensorMap_id
    pairTensorMap_comp splitTensorIso splitTensorIso_natural

/-- Only the old factor changes from channel coordinates to actual diagrams. -/
noncomputable def oldDiagramPresentation : Pairs A k ≌ Vec.{u,v} k × C₀ :=
  (@CategoryTheory.Equivalence.refl (Vec.{u,v} k) _).prod (G).symm

local notation "L" => oldDiagramPresentation χ H

/-- The monoidal structure on Vec times the *old diagram category*. -/
noncomputable def vecPlusTYCategory : MonoidalCategory (Vec.{u,v} k × C₀) := by
  letI := pairMonoidalCategory χ H
  exact Monoidal.transport L

/-- Evaluate the old components, take the specified four-term tensor of
pairs, and return the old component to the diagram category. -/
theorem vecPlusTY_tensor_obj (X Y : Vec.{u,v} k × C₀) :
    letI := vecPlusTYCategory χ H
    X ⊗ Y = (L).functor.obj
      (pairTensor ((L).inverse.obj X) ((L).inverse.obj Y)) := rfl

theorem vecPlusTY_tensor_hom {X Y X' Y' : Vec.{u,v} k × C₀} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := vecPlusTYCategory χ H
    f ⊗ g = (L).functor.map
      (pairTensorMap ((L).inverse.map f) ((L).inverse.map g)) := rfl

theorem vecPlusTY_unit_obj :
    letI := vecPlusTYCategory χ H
    𝟙_ (Vec.{u,v} k × C₀) = (L).functor.obj ((F).obj (familyUnit.{u,0} (WithOne A) k)) := rfl

noncomputable def oldDiagramPresentationMonoidal :
    letI := pairMonoidalCategory χ H
    letI := vecPlusTYCategory χ H
    (L).functor.Monoidal := by
  letI := pairMonoidalCategory χ H
  exact inferInstanceAs (Monoidal.equivalenceTransported (L)).functor.Monoidal

/-- On the image the unit map for the old coordinate change is the identity. -/
theorem oldPresentation_unit_map :
    letI := pairMonoidalCategory χ H
    letI := vecPlusTYCategory χ H
    letI := oldDiagramPresentationMonoidal χ H
    Functor.LaxMonoidal.ε (L).functor = 𝟙 ((L).functor.obj (𝟙_ _)) := by
  letI := pairMonoidalCategory χ H
  change (L).counitInv.app _ ≫ (L).functor.map ((L).unitInv.app _) = _
  exact (L).counitInv_functor_comp _

/-- On a pair of objects the only further change of coordinates is the old
evaluation unit isomorphism in each factor of the four-term tensor. -/
theorem oldPresentation_tensor_map (X Y : Pairs A k) :
    letI := pairMonoidalCategory χ H
    letI := vecPlusTYCategory χ H
    letI := oldDiagramPresentationMonoidal χ H
    Functor.LaxMonoidal.μ (L).functor X Y =
      (L).functor.map (pairTensorMap ((L).unitInv.app X) ((L).unitInv.app Y)) := by
  letI := pairMonoidalCategory χ H
  change (L).counitInv.app _ ≫ (L).functor.map
    ((L).unitInv.app _ ≫ pairTensorMap ((L).unitInv.app X) ((L).unitInv.app Y)) = _
  rw [Functor.map_comp, ← Category.assoc, CategoryTheory.Equivalence.counitInv_functor_comp]
  exact Category.id_comp _

/-- On the diagram product, reindex the outer pair before and after the
associator of the four-summand product. The reindexing uses only old evaluation. -/
theorem vecPlusTY_associator_map (X Y Z : Vec.{u,v} k × C₀) :
    letI := pairMonoidalCategory χ H
    letI := vecPlusTYCategory χ H
    (α_ X Y Z).hom = (L).functor.map
      ((pairTensorMap ((L).unitInv.app _) (𝟙 ((L).inverse.obj Z)) ≫
          (α_ ((L).inverse.obj X) ((L).inverse.obj Y) ((L).inverse.obj Z)).hom) ≫
        pairTensorMap (𝟙 ((L).inverse.obj X)) ((L).unit.app _)) := rfl

/-- The additive decomposition into the new unit and the old diagram category,
with its strong tensor and unit comparisons. -/
noncomputable def vecPlusTYMonoidal :
    letI := ErasedWord.additiveMonoidalCategory J χ H
    letI := vecPlusTYCategory χ H
    (vecPlusTY χ H).functor.Monoidal := by
  letI := ErasedWord.additiveMonoidalCategory J χ H
  letI := familyMonoidalCategory J χ H
  letI := ErasedWord.additiveEvaluationMonoidal J χ H
  letI := pairMonoidalCategory χ H
  letI := splitMonoidal χ H
  letI := vecPlusTYCategory χ H
  letI := oldDiagramPresentationMonoidal χ H
  exact inferInstanceAs (((K).functor ⋙ F) ⋙ (L).functor).Monoidal

/-- Both directions are strong monoidal and the adjoint-equivalence unit
and counit are monoidal. -/
theorem vecPlusTY_isMonoidal :
    letI := ErasedWord.additiveMonoidalCategory J χ H
    letI := vecPlusTYCategory χ H
    letI := vecPlusTYMonoidal χ H
    letI := (vecPlusTY χ H).inverseMonoidal
    (vecPlusTY χ H).IsMonoidal := by
  letI := ErasedWord.additiveMonoidalCategory J χ H
  letI := vecPlusTYCategory χ H
  letI := vecPlusTYMonoidal χ H
  letI := (vecPlusTY χ H).inverseMonoidal
  infer_instance

/-- The tensorator on two finite sums of actual diagrams, in the order of
Lean composition: change the old coordinates, match fusion copies, then
apply the concatenation comparison of diagram evaluation. -/
theorem vecPlusTY_tensor_map (X Y : C₊) :
    letI := ErasedWord.additiveMonoidalCategory J χ H
    letI := vecPlusTYCategory χ H
    letI := vecPlusTYMonoidal χ H
    Functor.LaxMonoidal.μ (vecPlusTY χ H).functor X Y =
      (L).functor.map (pairTensorMap ((L).unitInv.app ((F).obj ((K).functor.obj X)))
                                      ((L).unitInv.app ((F).obj ((K).functor.obj Y)))) ≫
      (L).functor.map ((splitTensorIso ((K).functor.obj X) ((K).functor.obj Y)).hom ≫
        (F).map (ErasedWord.sumComparison J χ H X Y).hom) := by
  letI := ErasedWord.additiveMonoidalCategory J χ H
  letI := familyMonoidalCategory J χ H
  letI := ErasedWord.additiveEvaluationMonoidal J χ H
  letI := pairMonoidalCategory χ H
  letI := splitMonoidal χ H
  letI := vecPlusTYCategory χ H
  letI := oldDiagramPresentationMonoidal χ H
  change Functor.LaxMonoidal.μ (((K).functor ⋙ F) ⋙ (L).functor) X Y = _
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
    ErasedWord.evaluation_tensor_map J χ H, split_tensor_map χ H, oldPresentation_tensor_map χ H]
  rfl

/-- Evaluate the ambient empty boundary, then apply the split functor and
the old-coordinate change to obtain the unit comparison. -/
theorem vecPlusTY_unit_map :
    letI := ErasedWord.additiveMonoidalCategory J χ H
    letI := vecPlusTYCategory χ H
    letI := vecPlusTYMonoidal χ H
    Functor.LaxMonoidal.ε (vecPlusTY χ H).functor =
      (L).functor.map ((F).map (ErasedWord.sumUnitIso J χ H).hom) := by
  letI := ErasedWord.additiveMonoidalCategory J χ H
  letI := familyMonoidalCategory J χ H
  letI := ErasedWord.additiveEvaluationMonoidal J χ H
  letI := pairMonoidalCategory χ H
  letI := splitMonoidal χ H
  letI := vecPlusTYCategory χ H
  letI := oldDiagramPresentationMonoidal χ H
  change Functor.LaxMonoidal.ε (((K).functor ⋙ F) ⋙ (L).functor) = _
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
    ErasedWord.evaluation_unit_map J χ H, split_unit_map χ H, oldPresentation_unit_map χ H]
  exact (Category.id_comp _).trans (congrArg (L).functor.map (Category.id_comp _))

end TYSemigroups.AdjoinedUnit
