import TYSemigroups.TYChannelCoefficients
import TYSemigroups.RawFourierRecognition

/-! # The necessary TY data of an arbitrary categorical realization
Begin with the binary fusion products in an actual monoidal category. Normalize
the multiplication, absorption and red-square vertices, read the resulting
table off the associator, and apply its proved component pentagon. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
open BlackAssociator VertexGauge VertexGauge.RawCoefficients
noncomputable section
variable {A C k : Type*} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category C] [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]
    (v : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
    (L : ∀ a : A, X (some a) ⊗ X none ≅ X none)
    (R : ∀ a : A, X none ⊗ X (some a) ≅ X none)
    (sq : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)

private theorem tensorScalars {C k : Type*} [Category C] [Field k] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    TensorScalars (Semigroupal.ofMonoidal C) k where
  left c f g := by simp [Semigroupal.ofMonoidal,tensorHom_def,MonoidalLinear.smul_whiskerRight]
  right c f g := by simp [Semigroupal.ofMonoidal,tensorHom_def,MonoidalLinear.whiskerLeft_smul]

include v R sq in
theorem exists_fourier_vertices [DecidableEq A] :
    ∃ (v' : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
      (R' : ∀ a : A, X none ⊗ X (some a) ≅ X none)
      (sq' : X none ⊗ X none ≅ ⨁ fun a : A => X (some a)),
      FourierForm (raw (k:=k) X v' L R' sq' labels) := by
  let Y := fun a : A => X (some a)
  let P := Semigroupal.ofMonoidal C
  let sep {a b : A} (f : Y a ≅ Y b) := Option.some.inj (labels f)
  obtain ⟨v',sq',R',ho,hu,hv,hB,hE⟩ :=
    exists_normalVertices P Y (X none) v L R sq (@sep) (tensorScalars (C:=C) (k:=k))
  let r := raw (k:=k) X v' L R' sq' labels
  refine ⟨v',R',sq',fourierForm_of_pentagon r (raw_component X v' L R' sq' labels) ?_ ?_⟩
  · exact ThreeRedExtraction.associatorMatrix_isUnit _ _ _
  · have wo : r.omega = fun _ _ _ => 1 := funext fun a => funext fun b => funext fun c => ho a b c
    have wu : r.u = fun _ _ => 1 := funext fun a => funext fun b => hu a b
    have wv : r.v = fun _ _ => 1 := funext fun a => funext fun b => hv a b
    have wb : r.B = fun _ _ => 1 := funext fun a => funext fun x => hB a (a⁻¹*x)
    have we : r.E = fun _ _ => 1 := funext fun b => funext fun x => hE (x*b⁻¹) b
    change r = normalized r.chi r.d r.T
    cases hr : r with
    | mk o u w c B d E T =>
      rw [hr] at wo wu wv wb we
      dsimp only at *
      subst o; subst u; subst w; subst B; subst E
      rfl

include X v L R sq labels in
/-- The group and characteristic obstructions in Theorem 4E.10. -/
theorem comm_and_order : (∀ a b : A, a*b=b*a) ∧ (Fintype.card A : k) ≠ 0 := by
  classical
  obtain ⟨_,_,_,h⟩ := exists_fourier_vertices (k:=k) X v L R sq labels
  exact ⟨h.commutes,fun e => (zero_ne_one : (0:k) ≠ 1) (by simpa only [e,zero_mul] using h.normalization)⟩

end
end TYSemigroups.TYChannels
