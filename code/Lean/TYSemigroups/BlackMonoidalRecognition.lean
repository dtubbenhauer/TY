import TYSemigroups.BlackSemisimpleRecognition
import TYSemigroups.BlackGradedMonoidal
import TYSemigroups.SemigroupalUnit
import Mathlib.CategoryTheory.Monoidal.Linear

/-! # The normalized monoidal recognition theorem for §2G
Normalize by rescaling the multiplication maps themselves. Essential
surjectivity furnishes a unit comparison and both coherence laws follow. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.Semigroupal
noncomputable section
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (E : (ofMonoidal C).Equivalence (ofMonoidal D))

def Equivalence.unitObjectIso : 𝟙_ D ≅ E.underlying.functor.obj (𝟙_ C) := by
  let F := E.underlying.functor
  let Y := E.underlying.inverse.obj (𝟙_ D)
  let i : F.obj Y ≅ 𝟙_ D := E.underlying.counitIso.app _
  exact i.symm ≪≫ (F.mapIso (λ_ Y)).symm ≪≫ (E.comparison.μ _ _).symm ≪≫
    (Iso.refl _ ⊗ i) ≪≫ ρ_ _

def Equivalence.coreMonoidal : E.underlying.functor.CoreMonoidal :=
  E.comparison.withUnit E.unitObjectIso
end
end TYSemigroups.Semigroupal

namespace TYSemigroups.BlackAssociator
open Semigroupal BlackGraded
noncomputable section
variable {S k C : Type*} [Monoid S] [Field k] [IsAlgClosed k]
  [Category C] [Preadditive C] [Linear k C] [HasKernels C]
  (P : Semigroupal C) (X : S → C) [∀ a, Simple (X a)]
  [∀ a, FiniteDimensional k (X a ⟶ X a)]
  (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) (lin : TensorScalars P k)

def normalizedVertices := scaledVertices P X v (BlackCocycle.unitGauge (coefficient (k := k) P X v))

include lin in
theorem normalizedVertices_normalized :
    BlackCocycle.Normalized (coefficient (k := k) P X (normalizedVertices P X v (k := k))) := by
  let ω := coefficient (k := k) P X v
  let z := BlackCocycle.unitGauge ω
  have h := coefficient_change P X v lin (scaledVertices P X v z) z (fun _ _ => rfl)
  have eq : coefficient (k := k) P X (normalizedVertices P X v (k := k)) =
      fun a b c => ω a b c * BlackCocycle.coboundary z a b c := by funext a b c; exact h a b c
  rw [eq]
  exact (BlackCocycle.normalize_at_unit (coefficient_isCocycle P X v lin)).2

variable [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
omit [IsAlgClosed k] [HasKernels C] [HasFiniteBiproducts C] in
private theorem tensorLinear : TensorScalars (ofMonoidal C) k where
  left c f g := by simp [ofMonoidal, tensorHom_def, MonoidalLinear.smul_whiskerRight]
  right c f g := by simp [ofMonoidal, tensorHom_def, MonoidalLinear.whiskerLeft_smul]

omit [HasKernels C] [HasFiniteBiproducts C] in
private theorem tensorAdditive : (ofMonoidal C).Biadditive where
  zero_left g := by simp [ofMonoidal, tensorHom_def]
  zero_right f := by simp [ofMonoidal, tensorHom_def]
  add_left f f' g := by simp [ofMonoidal, tensorHom_def, Preadditive.add_comp]
  add_right f g g' := by simp [ofMonoidal, tensorHom_def, Preadditive.comp_add]

theorem exists_monoidal_equivalence
    (p : ∀ a b, X a ⊗ X b ≅ X (a*b))
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (decomposes : ∀ Y : C, ∃ (n : ℕ) (f : Fin n → S), Nonempty ((⨁ fun i => X (f i)) ≅ Y)) :
    ∃ (ω : BlackCocycle.Cocycle S kˣ) (hn : BlackCocycle.Normalized ω.val),
      letI := BlackGraded.monoidal ω.val ω.property hn
      ∃ E : BlackGraded.Space S k ≌ C, E.functor.Additive ∧ E.functor.Linear k ∧
        Nonempty E.functor.CoreMonoidal := by
  let T := ofMonoidal C
  let L := tensorLinear (C := C) (k := k)
  let A := tensorAdditive (C := C)
  let p' := normalizedVertices T X p (k := k)
  let ω : BlackCocycle.Cocycle S kˣ := ⟨coefficient T X p', coefficient_isCocycle T X p' L⟩
  have hn : BlackCocycle.Normalized ω.val := normalizedVertices_normalized T X p L
  refine ⟨ω, hn, ?_⟩
  letI := BlackGraded.monoidal ω.val ω.property hn
  let E : (ofMonoidal (BlackGraded.Space S k)).Equivalence T :=
    semisimpleEquivalence T X p' L A labels decomposes
  exact ⟨E.underlying, inferInstanceAs (realization (k := k) T X A).Additive,
    inferInstanceAs ((realization (k := k) T X A).Linear k), ⟨E.coreMonoidal⟩⟩
end
end TYSemigroups.BlackAssociator
