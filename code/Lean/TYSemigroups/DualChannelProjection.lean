import TYSemigroups.DualChannels

/-! Mates of the dual generating vertices and their double mates. -/

namespace TYSemigroups.Diagram.DualChannels
noncomputable section
open CategoryTheory MonoidalCategory

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "objL" x => ErasedWord.pos D (Word.one x)

private theorem reverse_ext {x y : Option A} {W : Word A}
    {f g : Hom D W ((Word.one (dualLabel y)).append (.one (dualLabel x)))}
    (hh : ∀ {u : Option A} (hu : out x y u), compQ D f (projection χ (reverse_channel hu)) =
        compQ D g (projection χ (reverse_channel hu))) : f = g := by
  have hproj (v : outputs J (dualLabel y) (dualLabel x)) :
      compQ D f (ofRaw D (.proj _ _ v)) = compQ D g (ofRaw D (.proj _ _ v)) := by
    obtain ⟨b, hb⟩ := v
    obtain ⟨u, rfl⟩ : ∃ u, dualLabel u = b := ⟨dualLabel b, dualLabel_dualLabel b⟩
    have hu : out x y u := by simpa only [dualLabel_dualLabel] using reverse_channel hb
    exact hh hu
  calc
    f = compQ D f (ofRaw D (.id _)) := (compQ_id_right D _).symm
    _ = compQ D g (ofRaw D (.id _)) := by
      rw [← vertex_complete D]
      simp only [map_sum, ← compQ_assoc, hproj]
    _ = g := compQ_id_right D _

/-- The mate of the fusion projection uses the nested right dual of the tensor source. -/
def projectionMate {x y t : Option A} (h : out x y t) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    (objL (dualLabel t)) ⟶ (objL (dualLabel y)) ⊗ (objL (dualLabel x)) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  exact Pivotal.mate (Pivotal.nested (simplePairing χ hτ x)
    (simplePairing χ hτ y)) (simplePairing χ hτ t)
      (show (objL x) ⊗ (objL y) ⟶ (objL t) from projection χ h)

private theorem mate_zero (u t : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    Pivotal.mate (simplePairing χ hτ u) (simplePairing χ hτ t) 0 = 0 := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  apply (Pivotal.Slides.mate _ _ _).unique
  change compQ D (tensorQ D 0 _) _ = compQ D (tensorQ D _ 0) _
  simp

private theorem mate_id (u : Option A) :
    letI := ErasedWord.positiveMonoidal J χ hτ
    Pivotal.mate (simplePairing χ hτ u) (simplePairing χ hτ u) (𝟙 (objL u)) =
      𝟙 (objL (dualLabel u)) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  exact (Pivotal.Slides.mate _ _ _).unique (Pivotal.Slides.id _)

omit [CommGroup A] in
include hτ in
theorem coefficient_ne_zero (x y : Option A) : coefficient τ x y ≠ 0 := by
  have ht : τ ≠ 0 := by intro h; simp [h] at hτ
  cases x <;> cases y <;> simp [coefficient, ht]

/-- A fusion projection has the reciprocal channel coefficient. -/
theorem projectionMate_eq {x y t : Option A} (h : out x y t) :
    projectionMate χ hτ h = (coefficient τ x y)⁻¹ • splitting χ (reverse_channel h) := by
  letI := ErasedWord.positiveMonoidal J χ hτ
  apply reverse_ext χ (x := x) (y := y)
  intro u hu
  have H := Pivotal.mate_comp (simplePairing χ hτ u)
    (Pivotal.nested (simplePairing χ hτ x) (simplePairing χ hτ y)) (simplePairing χ hτ t)
    (show (objL u) ⟶ (objL x) ⊗ (objL y) from splitting χ hu)
    (show (objL x) ⊗ (objL y) ⟶ (objL t) from projection χ h)
  change Pivotal.mate (simplePairing χ hτ u) (simplePairing χ hτ t) (compQ D (splitting χ hu) (projection χ h)) =
    compQ D (projectionMate χ hτ h) (splittingMate χ hτ hu) at H
  rw [splittingMate_eq, map_smul] at H
  have E := congrArg ((coefficient τ x y)⁻¹ • ·) H
  dsimp only at E
  rw [smul_smul, inv_mul_cancel₀ (coefficient_ne_zero hτ x y), one_smul] at E
  refine E.symm.trans ?_
  rw [map_smul, LinearMap.smul_apply]
  congr 1
  by_cases he : u = t
  · subst u
    rw [show compQ D (splitting χ hu) (projection χ h) = 𝟙 (objL t) from vertex_cancel D x y ⟨t,h⟩,
      mate_id]
    exact (vertex_cancel D _ _ ⟨_,reverse_channel h⟩).symm
  · have hdual : dualLabel t ≠ dualLabel u := fun eq => he (by simpa using congrArg dualLabel eq.symm)
    rw [show compQ D (splitting χ hu) (projection χ h) = 0 from
      vertex_orthogonal D _ _ _ _ (fun eq => he (congrArg Subtype.val eq)), mate_zero]
    exact (vertex_orthogonal D _ _ ⟨_, reverse_channel h⟩ ⟨_,reverse_channel hu⟩
      (fun eq => hdual (congrArg Subtype.val eq))).symm

end
end TYSemigroups.Diagram.DualChannels
