import TYSemigroups.PivotalCupRotation
import TYSemigroups.MixedHomDimension
import TYSemigroups.EmbeddedLocalVertices

/-! The same two-output rotation on the unreduced ambient diagram Hom-space.
Its boundary is the actual ideal identity strand; no ambient tensor unit is
used to bend or return it. -/
namespace TYSemigroups.Diagram.RedDuality
open ThreeRedTrees
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "e" => I.localUnit
local notation "U" => Word.one (some e)
local notation "m" => red (S := S)
local notation "cupₑ" => cup I χ (τ := τ) e rfl
local notation "idₘ" => ofRaw D (Raw.id m)

private abbrev rbUnit : outputs I none (some e) := ⟨none, by classical simp [outputs, FusionRules.simple]⟩
private abbrev brUnit : outputs I (some e) none := ⟨none, by classical simp [outputs, FusionRules.simple]⟩

/-- The bend (h_f) of the first red output. Its two end vertices are the
unitors for the ideal identity. -/
noncomputable def firstRedOutput : Hom D U pair →ₗ[k] Hom D m m where
  toFun f := compQ D (compQ D (ofRaw D (.incl _ _ (rbUnit I))) (tensorQ D idₘ f))
    (compQ D (tensorQ D (cap I χ e rfl) idₘ) (ofRaw D (.proj _ _ (brUnit I))))
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]
  map_smul' _ _ := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Reinsert the opposite red cup, place the bent coupon on its first output,
and apply the inverse pivotal component on its second output. In self-dual
strand coordinates that inverse has coefficient ρ. -/
noncomputable def rotateIdealCup (ρ : Pivotal.Sign k) : Module.End k (Hom D U pair) where
  toFun f := compQ D cupₑ (tensorQ D (firstRedOutput I χ f) ((ρ.val : k) • idₘ))
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply]
  map_smul' a f := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
    apply smul_comm

variable (H : (Fintype.card A : k) * τ^2 = 1)
include H in
theorem firstRedOutput_cup : firstRedOutput I χ cupₑ = idₘ :=
  right_left_snake I χ H e rfl

include H in
theorem rotateIdealCup_unitCup (ρ : Pivotal.Sign k) :
    rotateIdealCup I χ ρ cupₑ = (ρ.val : k) • cupₑ := by
  change compQ D cupₑ (tensorQ D (firstRedOutput I χ cupₑ) ((ρ.val : k) • idₘ)) = _
  have hid : tensorQ D idₘ idₘ = ofRaw D (Raw.id pair) := by
    rw [tensorQ_ofRaw]; exact law_eq D (.tensor_id m m)
  rw [firstRedOutput_cup I χ H, map_smul, map_smul, hid, compQ_id_right]

variable [Fintype S]

include H in
theorem idealCup_finrank : Module.finrank k (Hom D U pair) = 1 := by
  rw [mixedWord_finrank I χ τ H]
  have he : ∃ a : A, I.incl a = e := ⟨1,rfl⟩
  simp [mixedHomDimension, Word.redCount, Word.blackProduct, Word.one, Word.append,
    red, pair, he]

include H in
theorem rotateIdealCup_eq_smul (ρ : Pivotal.Sign k) :
    rotateIdealCup I χ (τ := τ) ρ = (ρ.val : k) • LinearMap.id := by
  have hcup : cupₑ ≠ 0 := by
    intro h0
    have h := firstRedOutput_cup I χ H
    rw [h0, map_zero] at h
    let E := RedCells.rootEndEquiv I χ τ H none
    have : (0:k) = 1 := (E.map_zero).symm.trans ((congrArg E h).trans E.map_one)
    exact zero_ne_one this
  apply LinearMap.ext
  intro f
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one (idealCup_finrank I χ H) hcup f
  rw [map_smul, rotateIdealCup_unitCup I χ H]
  exact smul_comm c (ρ.val : k) cupₑ

include H in
/-- Proposition 7E.7 on Hom(e,mm) for a possibly proper ideal. -/
theorem rotateIdealCup_trace (ρ : Pivotal.Sign k) :
    LinearMap.trace k _ (rotateIdealCup I χ (τ := τ) ρ) = (ρ.val : k) := by
  have hd := idealCup_finrank I χ H
  letI : FiniteDimensional k (Hom D U pair) := .of_finrank_eq_succ hd
  rw [rotateIdealCup_eq_smul I χ H, map_smul, LinearMap.trace_id, hd, Nat.cast_one,
    smul_eq_mul, mul_one]

end TYSemigroups.Diagram.RedDuality

namespace TYSemigroups.Diagram.ErasedWord
open CategoryTheory MonoidalCategory
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
local notation "C" => Mat_ (Object D₀)
local notation "m" => simpleSum J χ (τ := τ) none
local notation "e" => Word.one (some I.localUnit)
noncomputable local instance idealRotationMon : MonoidalCategory C := additiveMonoidalCategory J χ H

/-- Read the singleton matrix entry, identify its representative with two
positive red strands, and include the local diagram in the ambient semigroup. -/
noncomputable def includeTwoOutput : (𝟙_ C ⟶ m ⊗ m) →ₗ[k] Diagram.Hom D e ThreeRedTrees.pair where
  toFun f := (IdealRelabelling.includeIdeal I).mapHom χ τ H _ _ (compQ D₀
    (f PUnit.unit (PUnit.unit,PUnit.unit)) (pairingBoundary J χ none none).hom)
  map_add' f g := by
    change (IdealRelabelling.includeIdeal I).mapHom χ τ H _ _ (compQ D₀
      (_ + _) _) = _
    simp only [map_add, LinearMap.add_apply]
  map_smul' a f := by
    change (IdealRelabelling.includeIdeal I).mapHom χ τ H _ _ (compQ D₀
      (a • _) _) = _
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem includeTwoOutput_cup : includeTwoOutput I χ (redUnitCup χ (τ := τ)) =
    RedDuality.cup I χ I.localUnit rfl := by
  let p := redStrandPairing J χ H rfl
  let b := pairingBoundary J χ (τ := τ) none none
  have hf : (redUnitCup χ (τ := τ)) PUnit.unit (PUnit.unit,PUnit.unit) = p.coevaluation' := by
    simp [redUnitCup,singletonSumPairing,finiteSumExactPairing,sumCup,p]
  change (IdealRelabelling.includeIdeal I).mapHom χ τ H _ _
    (compQ D₀ ((redUnitCup χ) PUnit.unit (PUnit.unit,PUnit.unit)) b.hom) = _
  rw [hf]
  change (IdealRelabelling.includeIdeal I).mapHom χ τ H _ _
    (((RedDuality.cup J χ 1 rfl : pos D₀ _ ⟶ _) ≫ b.inv) ≫ b.hom) = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact IdealRelabelling.includeIdeal_map_cup I χ H

/-- The actual pivotal rotation under the inclusion into the positive diagram
Hom-space, including when the ambient semigroup has no tensor unit. -/
theorem includeTwoOutput_rotate (j : LocalPivotalStructure χ (τ := τ) hn.out) (f : 𝟙_ C ⟶ m ⊗ m) :
    includeTwoOutput I χ (rotateRedCup χ j f) =
      RedDuality.rotateIdealCup I χ (localPivotalEquiv χ H j) (includeTwoOutput I χ f) := by
  obtain ⟨a,rfl⟩ := redUnitCup_spans χ f
  simp only [map_smul, rotateRedCup_unitCup, includeTwoOutput_cup, RedDuality.rotateIdealCup_unitCup I χ H]

end TYSemigroups.Diagram.ErasedWord
