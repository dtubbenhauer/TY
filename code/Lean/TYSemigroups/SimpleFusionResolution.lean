import TYSemigroups.AmbientRigidityCriterion

/-! The generating fusion and splitting vertices as maps on the tensor of
two singleton simples of the reduced additive diagram category. The two
boundary isomorphisms insert erased units and collapse the singleton
matrix indices. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
universe u
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "D" => globalRelations I χ τ
local notation "J" => Mat_.embedding (Object D)
local notation "C" => Mat_ (Object D)
local notation "B" => simpleSum I χ (τ := τ)
noncomputable local instance simpleFusionResolutionMonoidalCategory : MonoidalCategory C := additiveMonoidalCategory I χ hn.out
variable (x y : Option S)
private noncomputable abbrev dom := pos D (rep (strand x ++ strand y))
private noncomputable abbrev cod (t : Option S) := pos D (rep (strand t))
local notation "U" => dom I χ (τ := τ) x y
local notation "V" => cod I χ (τ := τ)

noncomputable def pairSingletonIso : B x ⊗ B y ≅ (J).obj ⟨strand x ++ strand y⟩ :=
  permuteIso (Equiv.punitProd PUnit) (fun _ => Iso.refl _)

private noncomputable def wordP (o : outputs I x y) : U ⟶ V o.val :=
  (pairingBoundary I χ x y).hom ≫ (ofRaw D (.proj x y o) : pos D _ ⟶ pos D _) ≫
    eqToHom (congrArg (pos D) (rep_strand o.val).symm)
private noncomputable def wordI (o : outputs I x y) : V o.val ⟶ U :=
  eqToHom (congrArg (pos D) (rep_strand o.val)) ≫ (ofRaw D (.incl x y o) : pos D _ ⟶ pos D _) ≫
    (pairingBoundary I χ x y).inv

noncomputable def simpleFusionP (o : outputs I x y) : B x ⊗ B y ⟶ B o.val :=
  (pairSingletonIso I χ x y).hom ≫ (J).map (wordP I χ x y o)

noncomputable def simpleFusionI (o : outputs I x y) : B o.val ⟶ B x ⊗ B y :=
  (J).map (wordI I χ x y o) ≫ (pairSingletonIso I χ x y).inv

theorem simpleFusion_cancel (o : outputs I x y) :
    simpleFusionI I χ x y o ≫ simpleFusionP I χ x y o = 𝟙 (B o.val) := by
  suffices h : wordI I χ x y o ≫ wordP I χ x y o = 𝟙 (V o.val) by
    simp only [simpleFusionI, simpleFusionP, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
    exact ((J).congr_map h).trans ((J).map_id _)
  let P : pos D ((Word.one x).append (.one y)) ⟶ pos D (.one o.val) := ofRaw D (.proj x y o)
  let i : pos D (.one o.val) ⟶ pos D ((Word.one x).append (.one y)) := ofRaw D (.incl x y o)
  have hi : i ≫ P = 𝟙 _ := vertex_cancel D x y o
  simp only [wordI, wordP, Category.assoc, Iso.inv_hom_id_assoc]
  change _ ≫ i ≫ P ≫ _ = _
  rw [← Category.assoc i, hi]
  simp

theorem simpleFusion_complete :
    ∑ o : outputs I x y, simpleFusionP I χ (τ := τ) x y o ≫ simpleFusionI I χ x y o = 𝟙 _ := by
  let P (o : outputs I x y) : pos D ((Word.one x).append (.one y)) ⟶ pos D (.one o.val) :=
    ofRaw D (.proj x y o)
  let i (o : outputs I x y) : pos D (.one o.val) ⟶ pos D ((Word.one x).append (.one y)) :=
    ofRaw D (.incl x y o)
  have hi : ∑ o, P o ≫ i o = 𝟙 _ := vertex_complete D x y
  have hi' : ∑ o, wordP I χ x y o ≫ wordI I χ x y o = 𝟙 U := by
    have h (o : outputs I x y) : wordP I χ x y o ≫ wordI I χ x y o =
        (pairingBoundary I χ x y).hom ≫ (P o ≫ i o) ≫ (pairingBoundary I χ x y).inv := by
      simp [wordP, wordI, P, i]
    simp_rw [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hi, Category.id_comp, Iso.hom_inv_id]
  let z := pairSingletonIso I χ (τ := τ) x y
  have h (o : outputs I x y) : simpleFusionP I χ x y o ≫ simpleFusionI I χ x y o =
      z.hom ≫ (J).map (wordP I χ x y o ≫ wordI I χ x y o) ≫ z.inv := by
    simp [simpleFusionP, simpleFusionI, z]
  simp_rw [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum]
  change z.hom ≫ (J).map (∑ o, wordP I χ x y o ≫ wordI I χ x y o) ≫ z.inv = _
  refine (congrArg (fun v : Object.mk (R := D) (strand x ++ strand y) ⟶ ⟨strand x ++ strand y⟩ =>
    z.hom ≫ (J).map v ≫ z.inv) hi').trans ?_
  exact (by simp : z.hom ≫ (J).map (𝟙 _) ≫ z.inv = 𝟙 _)

end TYSemigroups.Diagram.ErasedWord
