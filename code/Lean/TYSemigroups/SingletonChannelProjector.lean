import TYSemigroups.ErasedVertices
import TYSemigroups.CategoricalChannelTraces
import TYSemigroups.SimpleFusionResolution

/-! Comparison of the projector on the tensor of singleton red sums with
the same two-red coupon included from the positive diagram category. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open ThreeRedTrees

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k] (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "B" => simpleSum J χ (τ := τ)
local notation "F" => includeCoupon χ (τ := τ)
local notation "K" => Mat_.embedding (Object D)
local notation "E" => positiveEquivalence D

noncomputable local instance singletonChannelProjectorMonoidalCategory : MonoidalCategory (Mat_ (Object D)) := additiveMonoidalCategory J χ hn.out

private noncomputable abbrev rrWord : Object D := ⟨strand none ++ strand none⟩
local notation "X" => rrWord χ (τ := τ)

/-- The positive representative of the tensor boundary, with the erased
boundary contractions and singleton summand reindexing. -/
noncomputable def binaryCouponIso : B none ⊗ B none ≅ (F).obj (pos D pair) :=
  pairSingletonIso J χ none none ≪≫ (K).mapIso
    ((E).unitIso.app X ≪≫ (E).inverse.mapIso (pairingBoundary J χ none none))

private theorem inverse_intertwines {C C' : Type*} [Category C] [Category C']
    (e : C ≌ C') {U : C} {V : C'} (b : e.functor.obj U ≅ V) (f : U ⟶ U) (g : V ⟶ V)
    (h : e.functor.map f ≫ b.hom = b.hom ≫ g) :
    f ≫ (e.unitIso.app U ≪≫ e.inverse.mapIso b).hom =
      (e.unitIso.app U ≪≫ e.inverse.mapIso b).hom ≫ e.inverse.map g := by
  have hn : f ≫ (e.unitIso.app U).hom = (e.unitIso.app U).hom ≫ e.inverse.map (e.functor.map f) :=
    e.unitIso.hom.naturality f
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc f, hn, Category.assoc, ← e.inverse.map_comp, h, e.inverse.map_comp]

/-- The representation of the named binary projector is conjugate to the
projection followed by the splitting on the same singleton tensor. -/
theorem binaryCouponIso_natural (a : A) :
    let o : outputs J none none := redChannels a
    (simpleFusionP J χ none none o ≫ simpleFusionI J χ none none o) ≫
      (binaryCouponIso χ (τ := τ)).hom =
    (binaryCouponIso χ).hom ≫ (F).map (binaryProjector D a : pos D pair ⟶ pos D pair) := by
  let o : outputs J none none := redChannels a
  let W := strandObject J χ (τ := τ) o.val
  let p : X ⟶ W := fusionVertex D none none o
  let i : W ⟶ X := splittingVertex D none none o
  let b := pairingBoundary J χ (τ := τ) none none
  let d : pos D pair ⟶ pos D pair := binaryProjector D a
  let c := (E).unitIso.app X ≪≫ (E).inverse.mapIso b
  let s := pairSingletonIso J χ (τ := τ) none none
  have hh : (E).functor.map (p ≫ i) ≫ b.hom = b.hom ≫ d := by
    let k := eqToIso (congrArg (pos D) (rep_strand o.val))
    let P : pos D pair ⟶ pos D (.one o.val) := ofRaw D (.proj none none o)
    let I : pos D (.one o.val) ⟶ pos D pair := ofRaw D (.incl none none o)
    change ((b.hom ≫ P ≫ k.inv) ≫ k.hom ≫ I ≫ b.inv) ≫ b.hom = b.hom ≫ P ≫ I
    simp
  have hc := inverse_intertwines E b (p ≫ i) d hh
  change ((s.hom ≫ (K).map p) ≫ (K).map i ≫ s.inv) ≫ s.hom ≫ (K).map c.hom =
    (s.hom ≫ (K).map c.hom) ≫ (K).map ((E).inverse.map d)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  exact congrArg (fun f => s.hom ≫ (K).map f) ((Category.assoc p i c.hom).symm.trans hc)

/-- Pull the included positive projector back to the tensor of singleton red sums. -/
theorem binaryCouponIso_conjugate (a : A) :
    let e := binaryCouponIso χ (τ := τ)
    e.hom ≫ (F).map (binaryProjector D a : pos D pair ⟶ pos D pair) ≫ e.inv =
      simpleFusionP J χ none none (redChannels a) ≫ simpleFusionI J χ none none (redChannels a) := by
  let e := binaryCouponIso χ (τ := τ)
  let o : outputs J none none := redChannels a
  have H := binaryCouponIso_natural χ (τ := τ) a
  change (simpleFusionP J χ none none o ≫ simpleFusionI J χ none none o) ≫ e.hom =
    e.hom ≫ (F).map (binaryProjector D a : pos D pair ⟶ pos D pair) at H
  change e.hom ≫ _ ≫ e.inv = _
  rw [← Category.assoc, ← H, Category.assoc, e.hom_inv_id, Category.comp_id]

end TYSemigroups.Diagram.ErasedWord
