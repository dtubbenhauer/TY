import TYSemigroups.PivotalStrandTraces
import TYSemigroups.PivotalChannelTest
import TYSemigroups.SimpleFusionResolution
import TYSemigroups.ErasedVertices
import TYSemigroups.SingletonMonoidal
import TYSemigroups.PivotalTransport
import TYSemigroups.ErasedDualChannels

/-! Embed both orientations of a reduced simple dual pair as singleton
matrices, using the cups and caps of the actual additive diagram category. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Fintype A] [Monoid S] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "D" => globalRelations I χ τ
local notation "hτ" => hn.out
local notation "W" => Object D
local notation "C" => Mat_ W
local notation "K" => Mat_.embedding W
noncomputable local instance liftWordMon : MonoidalCategory W := monoidal I χ hτ
noncomputable local instance liftMatMon : MonoidalCategory C := additiveMonoidalCategory I χ hτ

/-- Both orientations of the singleton pairing use the one-entry matrices
of the actual reduced cups and caps. -/
noncomputable def singletonMutual (P : Pivotal.Mutual W) : Pivotal.Mutual C :=
  ⟨(K).obj P.X, (K).obj P.Y, singletonSumPairing I χ hτ P.X P.Y P.p,
    singletonSumPairing I χ hτ P.Y P.X P.q⟩

private theorem singletonFusionI_entry (x y : Option S) (o : outputs I x y) :
    simpleFusionI I χ (τ := τ) x y o =
      (K).map (show (Object.mk (R := D) (strand o.val)) ⟶ (⟨strand x ++ strand y⟩ : W) from
        splittingVertex D x y o) ≫ (pairSingletonIso I χ x y).inv := rfl

noncomputable local instance : (K).Monoidal := singletonMonoidal I χ hτ

/-- The double bend of a binary map is fixed on singleton matrix boundaries
if and only if it is fixed on its underlying reduced-word boundaries. -/
theorem singleton_doubleMate_iff (T P Q : Pivotal.Mutual W) (f : T.X ⟶ P.X ⊗ Q.X) :
    let g := (K).map f ≫ (singletonTensorIso I χ P.X Q.X).inv
    Pivotal.PairedTriple.map T.triple (P.triple.tensor Q.triple) f = f ↔
      Pivotal.PairedTriple.map (singletonMutual I χ T).triple
        ((singletonMutual I χ P).triple.tensor (singletonMutual I χ Q).triple) g = g := by
  dsimp only
  apply Pivotal.Mutual.fixed_over_iff (F := K) (T' := singletonMutual I χ T)
    (P' := singletonMutual I χ P) (Q' := singletonMutual I χ Q)
    (singleton_capOver I χ T.p) (singleton_capOver I χ T.q) (singleton_capOver I χ P.p) (singleton_capOver I χ P.q)
    (singleton_capOver I χ Q.p) (singleton_capOver I χ Q.q)
  simp [Pivotal.Over, Pivotal.overTensor, singleton_δ]

private theorem singletonTensor_pair (x y : Option S) :
    singletonTensorIso I χ (Object.mk (R := D) (strand x)) ⟨strand y⟩ =
      pairSingletonIso I χ x y := by
  apply Iso.ext
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  simp [singletonTensorIso, pairSingletonIso, permuteIso, permuteMap]

section Local
local notation "J" => GroupIdeal.whole A
local notation "L" => Mat_ (Object (globalRelations J χ τ))
local notation "B" => simpleSum J χ (τ := τ)
local notation "M" => DualChannels.erasedMutual χ hτ
local notation "S₀" => singletonMutual J χ
noncomputable local instance singletonPivotalChannelRigidCategory : RigidCategory L := groupIdealAdditiveRigid χ hτ

private theorem singleton_comparison (t : Option A) :
    (S₀ (M t)).comparison = strandBidual χ hτ t := by
  rw [Pivotal.Mutual.comparison_eq]
  cases t <;> rfl

private theorem simpleFusionI_tensor_of_fixed {x y : Option A} (o : outputs J x y)
    (hf : Pivotal.PairedTriple.map (M o.val).triple ((M x).triple.tensor (M y).triple)
      (DualChannels.erasedSplitting χ hτ o.property) = DualChannels.erasedSplitting χ hτ o.property) :
    simpleFusionI J χ x y o ≫ ((strandBidual χ hτ x).hom ⊗ (strandBidual χ hτ y).hom) ≫
      (Pivotal.tensorComparison (B x) (B y)).hom =
      (strandBidual χ hτ o.val).hom ≫ (Pivotal.doubleDual L).map (simpleFusionI J χ x y o) := by
  have H := (singleton_doubleMate_iff J χ (M o.val) (M x) (M y)
    (DualChannels.erasedSplitting χ hτ o.property)).mp hf
  have hI : (Mat_.embedding (Object (globalRelations J χ τ))).map (DualChannels.erasedSplitting χ hτ o.property) ≫
      (singletonTensorIso J χ (M x).X (M y).X).inv = simpleFusionI J χ x y o := by
    rw [singletonFusionI_entry, ← singletonTensor_pair]
    rfl
  rw [hI] at H
  have h := Pivotal.Mutual.tensor_on_channel (S₀ (M o.val)) (S₀ (M x)) (S₀ (M y))
    (simpleFusionI J χ x y o) H
  simpa only [singleton_comparison] using h

/-- The normalized strand biduals obey the tensor law on every generating
splitting vertex of the actual local additive diagram category. -/
theorem simpleFusionI_tensor_pivotal (x y : Option A) (o : outputs J x y) :
    simpleFusionI J χ x y o ≫ ((strandBidual χ hτ x).hom ⊗ (strandBidual χ hτ y).hom) ≫
      (Pivotal.tensorComparison (B x) (B y)).hom =
      (strandBidual χ hτ o.val).hom ≫ (Pivotal.doubleDual L).map (simpleFusionI J χ x y o) :=
  simpleFusionI_tensor_of_fixed χ o (DualChannels.erasedSplitting_fixed χ hτ o.property)

end Local
end TYSemigroups.Diagram.ErasedWord
