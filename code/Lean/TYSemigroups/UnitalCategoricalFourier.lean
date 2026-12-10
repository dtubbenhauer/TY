import TYSemigroups.CategoricalFourierData
import TYSemigroups.TYUnitGauge

/-! # Categorical Fourier data with the genuine tensor unit

All eight entries of the actual associator and its unit vertices use a single
choice of fusion maps. The initial bases may be arbitrary.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
open VertexGauge VertexGauge.RawCoefficients BlackAssociator
noncomputable section
variable {A C k : Type*} [CommGroup A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category C] [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]
    (v : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
    (L : ∀ a : A, X (some a) ⊗ X none ≅ X none)
    (R : ∀ a : A, X none ⊗ X (some a) ≅ X none)
    (sq : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
    (labels : ∀ {a b}, (X a ≅ X b) → a = b) (η : X (some 1) ≅ 𝟙_ C)

include v L R sq in
theorem exists_unital_categorical_fourier_data :
    ∃ (v' : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
      (L' : ∀ a : A, X (some a) ⊗ X none ≅ X none)
      (R' : ∀ a : A, X none ⊗ X (some a) ≅ X none)
      (sq' : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
      (B : TYBicharacter A k) (τ : k),
      UnitVertices (fun a : A => X (some a)) (X none) v' L' R' η ∧
      (Fintype.card A : k) * τ ^ 2 = 1 ∧
      raw X v' L' R' sq' labels = normalized (fun a b => B.pairing a b)
        (fun a b => B.pairing a b) (B.fourier τ) := by
  classical
  let Y := fun a : A => X (some a)
  let P := Semigroupal.ofMonoidal C
  let sep {a b : A} (f : Y a ≅ Y b) := Option.some.inj (labels f)
  let lin : TensorScalars P k := {
    left c f g := by simp [P,Semigroupal.ofMonoidal,tensorHom_def,MonoidalLinear.smul_whiskerRight]
    right c f g := by simp [P,Semigroupal.ofMonoidal,tensorHom_def,MonoidalLinear.whiskerLeft_smul] }
  obtain ⟨v',L',sq',R',un,ho,hu,hv,hB,hE⟩ :=
    exists_unital_normal_basis Y (X none) v L R sq (@sep) η lin
  let r := raw (k:=k) X v' L' R' sq' labels
  have wo : r.omega = fun _ _ _ => 1 := funext fun a => funext fun b => funext fun c => ho a b c
  have wu : r.u = fun _ _ => 1 := funext fun a => funext fun b => hu a b
  have wv : r.v = fun _ _ => 1 := funext fun a => funext fun b => hv a b
  have wb : r.B = fun _ _ => 1 := funext fun a => funext fun x => hB a (a⁻¹*x)
  have we : r.E = fun _ _ => 1 := funext fun b => funext fun x => hE (x*b⁻¹) b
  have norm : r = normalized r.chi r.d r.T := by
    cases hr : r with
    | mk o u w c B d E T =>
      rw [hr] at wo wu wv wb we
      dsimp only at *
      subst o; subst u; subst w; subst B; subst E
      rfl
  have hp := raw_component (k:=k) X v' L' R' sq' labels
  have hn : (normalized r.chi r.d r.T).ComponentPentagon := norm ▸ hp
  obtain ⟨B,τ,hτ,hc,hd,hm⟩ := (normalizedSolutions_iff r.chi r.d r.T).mp
    ⟨componentPentagon_iff_normalRows.mp hn, ThreeRedExtraction.associatorMatrix_isUnit _ _ _⟩
  exact ⟨v',L',R',sq',B,τ,un,hτ,norm.trans (by rw [hd,hc,hm])⟩
end
end TYSemigroups.TYChannels
