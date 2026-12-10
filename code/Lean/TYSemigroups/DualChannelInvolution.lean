import TYSemigroups.DualChannelProjection
import TYSemigroups.DoubleMateComparison

/-! Double transposition of a binary fusion or splitting vertex, in the
monoidal category of positive local diagram words. We keep the two label
inversions explicit, then transport the endpoints by their canonical equalities. -/

namespace TYSemigroups.Diagram.DualChannels
noncomputable section
open CategoryTheory MonoidalCategory
open TYSemigroups.Pivotal

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Object D
local notation:max "objL" x:arg => ErasedWord.pos D (Word.one x)

/-- The two successive strand pairings, with the chosen caps in both orientations. -/
def strandTriple (x : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    PairedTriple C := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  exact ⟨objL x, objL (dualLabel x), objL (dualLabel (dualLabel x)),
    simplePairing χ hτ x, simplePairing χ hτ (dualLabel x)⟩

private theorem strand_mate_smul {X X' Y Y' : C} (p : letI := ErasedWord.positiveMonoidal J χ hτ;
    ExactPairing X X') (q : letI := ErasedWord.positiveMonoidal J χ hτ; ExactPairing Y Y')
    (z : k) (f : X ⟶ Y) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    mate p q (z • f) = z • mate p q f := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  apply (Slides.mate p q (z • f)).unique
  have H := Slides.mate p q f
  change compQ D (tensorQ D (z • mate p q f) _) _ = compQ D (tensorQ D _ (z • f)) _
  simp only [map_smul, LinearMap.smul_apply]
  exact congrArg (z • ·) H

/-- The geometric identification of a strand and its double inverse is an endpoint change. -/
def strandInvolution (x : Option A) :
    objL x ≅ objL (dualLabel (dualLabel x)) :=
  eqToIso (congrArg (fun t => objL t) (dualLabel_dualLabel x).symm)

private theorem splitting_relabel {x y t x' y' t' : Option A}
    (hx : x = x') (hy : y = y') (ht : t = t') (h : out x y t) (h' : out x' y' t') :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (show objL t ⟶ objL x ⊗ objL y from splitting χ h) ≫
      (eqToHom (congrArg (fun r => objL r) hx) ⊗ eqToHom (congrArg (fun r => objL r) hy)) =
    eqToHom (congrArg (fun r => objL r) ht) ≫
      (show objL t' ⟶ objL x' ⊗ objL y' from splitting χ h') := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  subst x'; subst y'; subst t'
  simp

private theorem projection_relabel {x y t x' y' t' : Option A}
    (hx : x = x') (hy : y = y') (ht : t = t') (h : out x y t) (h' : out x' y' t') :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (show objL x ⊗ objL y ⟶ objL t from projection χ h) ≫ eqToHom (congrArg (fun r => objL r) ht) =
      (eqToHom (congrArg (fun r => objL r) hx) ⊗ eqToHom (congrArg (fun r => objL r) hy)) ≫
        (show objL x' ⊗ objL y' ⟶ objL t' from projection χ h') := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  subst x'; subst y'; subst t'
  simp

local notation "P" => strandTriple χ hτ

/-- Twice bending an inclusion gives the same inclusion with twice-inverted labels.
The projection coefficient of the second bend cancels the splitting coefficient. -/
theorem splitting_doubleMate {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    PairedTriple.map (P t) ((P x).tensor (P y)) (splitting χ h) =
      splitting χ (reverse_channel (reverse_channel h)) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  change mate (nested (simplePairing χ hτ (dualLabel y)) (simplePairing χ hτ (dualLabel x)))
    (simplePairing χ hτ (dualLabel t)) (splittingMate χ hτ h) = _
  rw [splittingMate_eq]
  rw [strand_mate_smul χ hτ]
  change coefficient τ x y • projectionMate χ hτ (reverse_channel h) = _
  rw [projectionMate_eq, coefficient_reversed, smul_smul,
    mul_inv_cancel₀ (coefficient_ne_zero hτ x y), one_smul]

/-- Twice bending a projection gives the projection at the same channel. -/
theorem projection_doubleMate {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    PairedTriple.map ((P x).tensor (P y)) (P t) (projection χ h) =
      projection χ (reverse_channel (reverse_channel h)) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  change mate (simplePairing χ hτ (dualLabel t))
    (nested (simplePairing χ hτ (dualLabel y)) (simplePairing χ hτ (dualLabel x)))
    (projectionMate χ hτ h) = _
  rw [projectionMate_eq, strand_mate_smul χ hτ]
  change (coefficient τ x y)⁻¹ • splittingMate χ hτ (reverse_channel h) = _
  rw [splittingMate_eq, coefficient_reversed, smul_smul,
    inv_mul_cancel₀ (coefficient_ne_zero hτ x y), one_smul]

/-- Tensor compatibility on a binary inclusion with the literal label-involution
identifications on all three boundary strands. -/
theorem splitting_involution_natural {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (show objL t ⟶ objL x ⊗ objL y from splitting χ h) ≫
        ((strandInvolution χ (τ := τ) x).hom ⊗ (strandInvolution χ (τ := τ) y).hom) =
      (strandInvolution χ (τ := τ) t).hom ≫ PairedTriple.map (P t) ((P x).tensor (P y)) (splitting χ h) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  rw [splitting_doubleMate]
  exact splitting_relabel χ hτ (dualLabel_dualLabel x).symm (dualLabel_dualLabel y).symm (dualLabel_dualLabel t).symm h (reverse_channel (reverse_channel h))

/-- Tensor compatibility on a binary projection, including all red-red channels. -/
theorem projection_involution_natural {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (show objL x ⊗ objL y ⟶ objL t from projection χ h) ≫ (strandInvolution χ (τ := τ) t).hom =
      ((strandInvolution χ (τ := τ) x).hom ⊗ (strandInvolution χ (τ := τ) y).hom) ≫
        PairedTriple.map ((P x).tensor (P y)) (P t) (projection χ h) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  rw [projection_doubleMate]
  exact projection_relabel χ hτ (dualLabel_dualLabel x).symm (dualLabel_dualLabel y).symm (dualLabel_dualLabel t).symm h (reverse_channel (reverse_channel h))

end
end TYSemigroups.Diagram.DualChannels
