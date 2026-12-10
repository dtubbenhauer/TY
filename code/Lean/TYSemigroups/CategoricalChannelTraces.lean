import TYSemigroups.LocalPivotalParameters
import TYSemigroups.ThreeStrandPivotalClosure

/-! Categorical right closures of the original tree-pair coupons in the
additive local category. Cyclicity cuts the loop at the root of the tree. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open ThreeRedTrees PivotalTrace

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum J χ (τ := τ)
noncomputable local instance channelTraceMonoidal : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance channelTraceRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance channelTraceMonAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance channelTraceMonLin : MonoidalLinear k C := additiveMonoidalLinear J χ H

/-- A positive diagram, with any global-unit letters erased, as a singleton
in the additive local category. -/
noncomputable def includeCoupon : Diagram.Object D ⥤ C := (positiveEquivalence D).inverse ⋙ Mat_.embedding _
local notation "F" => includeCoupon χ (τ := τ)

private noncomputable def singletonIso (x : Option A) : (F).obj (pos D (.one x)) ≅ B x :=
  (Mat_.embedding _).mapIso (((positiveEquivalence D).inverse.mapIso
     (eqToIso (congrArg (pos D) (rep_strand x).symm))) ≪≫
    (positiveEquivalence D).unitIso.symm.app _)

private theorem trace_simple (j : 𝟭 C ≅ Pivotal.doubleDual C) (x : Option A) :
    right (j.app ((F).obj (pos D (.one x)))) (𝟙 _) = right (j.app (B x)) (𝟙 _) := by
  let e := singletonIso χ (τ := τ) x
  simpa only [Iso.hom_inv_id, Iso.inv_hom_id] using
    right_cyclic (j.app _) (j.app _) e.hom e.inv (j.hom.naturality e.hom)

/-- The loop cut at the root of the binary projector is the pivotal
dimension of its black channel. -/
theorem right_binaryProjector (j : 𝟭 C ≅ Pivotal.doubleDual C) (a : A) :
    right (j.app ((F).obj (pos D pair))) ((F).map (binaryProjector D a : pos D pair ⟶ pos D pair)) =
    right (j.app (B (some a))) (𝟙 _) := by
  classical
  let t : outputs J none none := ⟨some a, by simp [outputs,FusionRules.simple, GroupIdeal.whole]⟩
  let p : pos D pair ⟶ pos D (.one (some a)) := ofRaw D (Raw.proj none none t)
  let i : pos D (.one (some a)) ⟶ pos D pair := ofRaw D (Raw.incl none none t)
  change right _ ((F).map (p ≫ i)) = _
  rw [Functor.map_comp, right_cyclic _ (j.app _) _ _ (j.hom.naturality ((F).map p)), ← Functor.map_comp]
  have hi : i ≫ p = 𝟙 _ := vertex_cancel D _ _ t
  rw [hi, (F).map_id]
  exact trace_simple χ j (some a)

/-- The root cut of a three-strand matrix unit is the cancelling composite
of the two trees. Only matching indices close to a red identity. -/
theorem right_matrixUnit [DecidableEq A] (j : 𝟭 C ≅ Pivotal.doubleDual C) (a c : A) :
    right (j.app ((F).obj (pos D triple))) ((F).map
      (matrixUnit J χ (τ := τ) a c : pos D triple ⟶ pos D triple)) =
    if a = c then right (j.app (B none)) (𝟙 _) else 0 := by
  let p : pos D triple ⟶ pos D red := PL D c
  let i : pos D red ⟶ pos D triple := IL D a
  change right _ ((F).map (p ≫ i)) = _
  rw [Functor.map_comp, right_cyclic _ (j.app _) _ _ (j.hom.naturality ((F).map p)), ← Functor.map_comp]
  have hi : i ≫ p = if a = c then 𝟙 _ else 0 := cancelL D a c
  rw [hi]
  split_ifs
  · rw [(F).map_id]
    exact trace_simple χ j none
  · have hz : (F).map (0 : pos D red ⟶ pos D red) = 0 := by
      dsimp [includeCoupon]
      have : (positiveEquivalence D).inverse.PreservesZeroMorphisms := by
        letI : (toPositive D).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
        infer_instance
      simp
    rw [hz]
    exact map_zero (rightLinear (R := k) (j.app ((F).obj (pos D red))))

end TYSemigroups.Diagram.ErasedWord
