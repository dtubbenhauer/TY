import TYSemigroups.TYCoherenceExtension
import TYSemigroups.TYTensorExtension
import TYSemigroups.TYUnitGauge

/-! # The unit of the comparison between TY realizations

The comparison on black multiplication with both inputs the identity
label fixes the unit map of the entire additive equivalence. -/
open CategoryTheory CategoryTheory.MonoidalCategory

namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v
variable {A : Type u} {k : Type v} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k)
private abbrev couponFunctor := (M.additiveEquivalence N).functor
local notation "F" => couponFunctor M N
local notation "u" => M.binaryComparison N
local notation "μ" => M.extendBinary N u

/-- The comparison carries every black multiplication vertex with specified
output label to the corresponding actual multiplication vertex. -/
theorem compare_black_vertex {a b c : A} (h : a*b=c) :
    (u (some a) (some b)).hom ≫
      (F).map (BlackAssociator.vertex (Semigroupal.ofMonoidal M.C)
        (fun x => M.strand (some x)) M.blackBlack h).hom ≫ (M.preservesStrand N (some c)).hom =
    ((M.preservesStrand N (some a)).hom ⊗ (M.preservesStrand N (some b)).hom) ≫
      (BlackAssociator.vertex (Semigroupal.ofMonoidal N.C)
        (fun x => N.strand (some x)) N.blackBlack h).hom := by
  subst c
  simp [BlackAssociator.vertex, binaryComparison, ← Functor.map_comp_assoc]

variable (hm : BlackAssociator.UnitVertices (fun a : A => M.strand (some a)) (M.strand none)
  M.blackBlack M.blackRed M.redBlack M.unit)
variable (hn : BlackAssociator.UnitVertices (fun a : A => N.strand (some a)) (N.strand none)
  N.blackBlack N.blackRed N.redBlack N.unit)

include hm hn in
/-- The chosen unit comparison satisfies the left-unit square on the black
identity strand, by the normalization of the two black fusion bases. -/
theorem unitComparison_left_identity :
    (λ_ ((F).obj (M.strand (some 1)))).hom =
      (M.unitComparison N).hom ▷ (F).obj (M.strand (some 1)) ≫
      (μ (𝟙_ M.C) (M.strand (some 1))).hom ≫ (F).map (λ_ (M.strand (some 1))).hom := by
  let X := M.strand (some 1)
  let Y := N.strand (some 1)
  let p := M.preservesStrand N (some 1)
  have comp := compare_black_vertex M N (one_mul (1:A))
  rw [hm.blackLeft, hn.blackLeft, ← extendBinary_strand M N u] at comp
  change (μ X X).hom ≫ (F).map (M.unit.hom ▷ X ≫ (λ_ X).hom) ≫ p.hom =
    (p.hom ⊗ p.hom) ≫ N.unit.hom ▷ Y ≫ (λ_ Y).hom at comp
  have nat : (F).map M.unit.hom ▷ (F).obj X ≫ (μ (𝟙_ M.C) X).hom =
      (μ X X).hom ≫ (F).map (M.unit.hom ▷ X) := by
    have h := extendBinary_natural M N u M.unit.hom (𝟙 X)
    change ((F).map M.unit.hom ⊗ (F).map (𝟙 X)) ≫ (μ (𝟙_ M.C) X).hom =
      (μ X X).hom ≫ (F).map (M.unit.hom ⊗ 𝟙 X) at h
    rw [(F).map_id X, tensorHom_id, tensorHom_id] at h
    exact h
  have cancel : (p.hom ≫ N.unit.hom) ▷ (F).obj X ≫ (M.unitComparison N).hom ▷ (F).obj X =
      (F).map M.unit.hom ▷ (F).obj X := by
    rw [← comp_whiskerRight]
    simp [unitComparison, p]
  have align : (p.hom ≫ N.unit.hom) ▷ (F).obj X ≫ (λ_ ((F).obj X)).hom ≫ p.hom =
      (p.hom ⊗ p.hom) ≫ N.unit.hom ▷ Y ≫ (λ_ Y).hom := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc, ← leftUnitor_naturality,
      ← whisker_exchange_assoc, Category.assoc]
  apply (cancel_epi ((p.hom ≫ N.unit.hom) ▷ (F).obj X)).mp
  apply (cancel_mono p.hom).mp
  change ((p.hom ≫ N.unit.hom) ▷ (F).obj X ≫ (λ_ ((F).obj X)).hom) ≫ p.hom =
    ((p.hom ≫ N.unit.hom) ▷ (F).obj X ≫ (M.unitComparison N).hom ▷ (F).obj X ≫
      (μ (𝟙_ M.C) X).hom ≫ (F).map (λ_ X).hom) ≫ p.hom
  simp only [Category.assoc, reassoc_of% cancel, reassoc_of% nat, ← Functor.map_comp_assoc]
  exact align.trans comp.symm

include hm hn in
/-- For normalized vertices both unit coherences use the originally
specified unit comparison on every object. -/
theorem coreMonoidalOfVertices_unit
    (hs : ∀ a b c, Coherence.AssocAt F μ (M.strand a) (M.strand b) (M.strand c)) :
    (Coherence.coreMonoidalOfStrands M.strandResolution F μ (fun f g => extendBinary_natural M N u f g)
      (M.unitComparison N) hs).εIso = M.unitComparison N :=
  Coherence.coreMonoidalOfStrands_unit M.strandResolution F μ (fun f g => extendBinary_natural M N u f g)
    (M.unitComparison N) hs M.unit (unitComparison_left_identity M N hm hn)

end
end TYSemigroups.TYChannels.Realization
