import TYSemigroups.DualChannelInvolution
import TYSemigroups.PivotalTransport
import TYSemigroups.PositivePairingComparison
import TYSemigroups.ErasedVertices

/-! Normalized trivalent generators on reduced local boundaries, including the
empty representative of the local unit. Their images use the monoidal comparison
of the existing positive-representative functor. -/
namespace TYSemigroups.Diagram.DualChannels

open CategoryTheory MonoidalCategory
universe u
variable {A : Type u} {k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "F" => ErasedWord.toPositive D
local notation "S₀" => ErasedWord.strandObject J χ (τ := τ)
local notation "objL" x => ErasedWord.pos D (Word.one x)

/-- Identification of the positive representative of one reduced simple with its strand. -/
noncomputable def strandRepresentative (x : Option A) : (F).obj (S₀ x) ≅ (objL x) :=
  eqToIso (congrArg (ErasedWord.pos D) (ErasedWord.rep_strand x))

/-- The generating inclusion including any erasure at its input or output. -/
noncomputable abbrev erasedSplitting {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.monoidal J χ hτ
    S₀ t ⟶ (S₀ x) ⊗ (S₀ y) :=
  ErasedWord.splittingVertex D x y ⟨t,h⟩

noncomputable abbrev erasedProjection {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.monoidal J χ hτ
    (S₀ x) ⊗ (S₀ y) ⟶ S₀ t :=
  ErasedWord.fusionVertex D x y ⟨t,h⟩

/-- The cap-transport square can thus be checked on the positive generating inclusion. -/
theorem erasedSplitting_representative {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    letI := ErasedWord.monoidal J χ hτ
    letI := (ErasedWord.representativeCoreMonoidal J χ hτ).toMonoidal
    (F).map (erasedSplitting χ hτ h) =
      (strandRepresentative χ t).hom ≫
      (show (objL t) ⟶ (objL x) ⊗ (objL y) from splitting χ h) ≫
      ((strandRepresentative χ x).inv ⊗ (strandRepresentative χ y).inv) ≫
      Functor.LaxMonoidal.μ F (S₀ x) (S₀ y) := by
  rfl

theorem erasedProjection_representative {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    letI := ErasedWord.monoidal J χ hτ
    letI := (ErasedWord.representativeCoreMonoidal J χ hτ).toMonoidal
    (F).map (erasedProjection χ hτ h) =
      Functor.OplaxMonoidal.δ F (S₀ x) (S₀ y) ≫
      ((strandRepresentative χ x).hom ⊗ (strandRepresentative χ y).hom) ≫
      (show (objL x) ⊗ (objL y) ⟶ (objL t) from projection χ h) ≫
      (strandRepresentative χ t).inv := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  letI := ErasedWord.monoidal J χ hτ
  letI := (ErasedWord.representativeCoreMonoidal J χ hτ).toMonoidal
  change (_ ≫ _) ≫ _ ≫ _ = _
  rw [Category.assoc]
  rfl

/-- The positive simple pairing in the opposite orientation, with bidual
boundary literally the original strand. -/
noncomputable def oppositeSimplePairing (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    ExactPairing (objL (dualLabel x)) (objL x) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  cases x with
  | none => exact ErasedWord.redPositivePairing J χ hτ rfl
  | some a =>
    let u : Aˣ := ⟨a, a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
    exact ErasedWord.positiveBlackUnitPairing J χ hτ u⁻¹

/-- The concrete mutual pair of reduced simples, using the inverse black unit or
the same chosen red pair on the reverse orientation. -/
noncomputable def erasedMutual (x : Option A) :
    letI := ErasedWord.monoidal J χ hτ
    Pivotal.Mutual (ErasedWord.Object D) := by
  letI := ErasedWord.monoidal J χ hτ
  exact ⟨S₀ x, S₀ (dualLabel x),
    ErasedWord.singleStrandPairing J χ hτ x (dualLabel x) (simplePairing χ hτ x),
    ErasedWord.singleStrandPairing J χ hτ (dualLabel x) x (oppositeSimplePairing χ hτ x)⟩

private theorem change_eval_input {x x' y t : Option A} (hx : x = x')
    (h : out x y t) (h' : out x' y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    projection χ h =
      eqToHom (congrArg (ErasedWord.pos D ∘ Word.one) hx) ▷ (objL y) ≫ projection χ h' := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  subst x'
  simp

theorem oppositeSimplePairing_cap (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (oppositeSimplePairing χ hτ x).evaluation' =
      (strandInvolution χ x).hom ▷ (objL (dualLabel x)) ≫ (simplePairing χ hτ (dualLabel x)).evaluation' := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  cases x with
  | none =>
    change _ = 𝟙 (objL (none : Option A)) ▷ _ ≫ _
    simp
  | some a =>
    have hp : out (some a) (some a⁻¹) (some (1 : A)) := by simp [out, outputs, FusionRules.simple]
    change projection χ hp = _ ≫ (simplePairing χ hτ (some a⁻¹)).evaluation'
    rw [simplePairing_cap, cap_black]
    exact change_eval_input χ hτ (dualLabel_dualLabel (some a)).symm hp (eval_channel (some a⁻¹))

open Pivotal

noncomputable def positiveMutual (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    Mutual (Diagram.Object D) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  exact ⟨(objL x), (objL (dualLabel x)), simplePairing χ hτ x, oppositeSimplePairing χ hτ x⟩

private theorem mutual_to_double (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    PairedTriple.map (positiveMutual χ hτ x).triple (strandTriple χ hτ x) (𝟙 (objL x)) =
      (strandInvolution χ x).hom := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  apply PairedTriple.map_eq _ _ (Slides.id (simplePairing χ hτ x))
  change _ ≫ (simplePairing χ hτ (dualLabel x)).evaluation' =
    (objL x) ◁ 𝟙 (objL (dualLabel x)) ≫ (oppositeSimplePairing χ hτ x).evaluation'
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, oppositeSimplePairing_cap]
  rfl

local notation "Pm" => positiveMutual χ hτ
local notation "Pt" => strandTriple χ hτ
local notation "Em" => erasedMutual χ hτ

theorem positiveSplitting_fixed {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    PairedTriple.map (Pm t).triple ((Pm x).triple.tensor (Pm y).triple) (splitting χ h) = splitting χ h := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  let K := tensorIso (strandInvolution χ (τ := τ) x) (strandInvolution χ (τ := τ) y)
  apply (cancel_mono K.hom).mp
  change _ ≫ ((strandInvolution χ x).hom ⊗ (strandInvolution χ y).hom) = _
  rw [show K.hom = (strandInvolution χ x).hom ⊗ (strandInvolution χ y).hom from rfl,
    splitting_involution_natural χ hτ h]
  rw [← mutual_to_double χ hτ x, ← mutual_to_double χ hτ y, ← mutual_to_double χ hτ t,
    ← PairedTriple.map_tensor, ← PairedTriple.map_comp, ← PairedTriple.map_comp]
  apply congrArg (PairedTriple.map (Pm t).triple ((Pt x).tensor (Pt y)))
  let i : (objL t) ⟶ (objL x) ⊗ (objL y) := splitting χ h
  change i ≫ (𝟙 (objL x) ⊗ 𝟙 (objL y)) = 𝟙 (objL t) ≫ i
  rw [tensor_id, Category.comp_id, Category.id_comp]

/-- Reflection through the faithful positive representative identifies the double
mate of every reduced splitting with that same trivalent generator. -/
theorem erasedSplitting_fixed {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.monoidal J χ hτ
    PairedTriple.map (Em t).triple ((Em x).triple.tensor (Em y).triple) (erasedSplitting χ hτ h) =
      erasedSplitting χ hτ h := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  letI := ErasedWord.monoidal J χ hτ
  letI := (ErasedWord.representativeCoreMonoidal J χ hτ).toMonoidal
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨hτ⟩
  let E := strandRepresentative χ (τ := τ)
  have first (v : Option A) : CapOver F (Em v).p (Pm v).p (E v) (E (dualLabel v)) :=
    ErasedWord.representative_cap J χ v (dualLabel v) _
  have second (v : Option A) : CapOver F (Em v).q (Pm v).q (E (dualLabel v)) (E v) :=
    ErasedWord.representative_cap J χ (dualLabel v) v _
  have inc : Pivotal.Over (E t) (overTensor F (E x) (E y)) (erasedSplitting χ hτ h)
      (show (objL t) ⟶ (objL x) ⊗ (objL y) from splitting χ h) := by
    unfold Pivotal.Over
    rw [← Iso.eq_comp_inv, erasedSplitting_representative]
    simp [overTensor, E, Category.assoc]
  exact (Mutual.fixed_over_iff (first t) (second t) (first x) (second x)
    (first y) (second y) inc).mpr (positiveSplitting_fixed χ hτ h)

end TYSemigroups.Diagram.DualChannels
