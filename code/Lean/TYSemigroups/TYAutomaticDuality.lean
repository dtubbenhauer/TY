import TYSemigroups.CategoricalTYNecessity
import TYSemigroups.SimpleSnake

/-! The unit-channel entry of the original red associator is nonzero in the
normalizing gauge. Use its splitting inclusion and fusion projection to produce
a self-duality on the actual red object. This applies even if the chosen
absorption vertices at the black identity differ from the monoidal unitors. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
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
    (unit : 𝟙_ C ≅ X (some 1))

include k v L R sq labels unit in
theorem red_selfDual : Nonempty (ExactPairing (X none) (X none)) := by
  classical
  obtain ⟨v',R',sq',fourier⟩ := exists_fourier_vertices (k:=k) X v L R sq labels
  let s := ThreeRedExtraction.splittingOfIso sq'
  let T := ThreeRedExtraction.associatorMatrix (k:=k) s L R'
  have nz : T 1 1 ≠ 0 := by
    have eq : (Fintype.card A:k) * T 1 1 ^ 2 = 1 := fourier.normalization
    intro h
    simp [h] at eq
  apply SimpleSnake.exactPair_of_overlap (k:=k) unit (L 1) (R' 1) (s.incl 1) (s.proj 1)
  rw [← Category.assoc (L 1).inv, ← ThreeRedExtraction.associatorMatrix_entry (k:=k) s L R' 1 1]
  exact smul_ne_zero nz (id_nonzero (X none))

include k v unit in
omit [Fintype A] [HasBiproduct (fun a : A => X (some a))] in
theorem black_inverseDual (a : A) : Nonempty (ExactPairing (X (some a)) (X (some a⁻¹))) := by
  let b := unit ≪≫ eqToIso (congrArg (fun q : A => X (some q)) (mul_inv_cancel a).symm) ≪≫ (v a a⁻¹).symm
  let d := v a⁻¹ a ≪≫ eqToIso (congrArg (fun q : A => X (some q)) (inv_mul_cancel a)) ≪≫ unit.symm
  apply SimpleSnake.exactPair_of_nonzero (k:=k) b.hom d.hom
  haveI : IsIso (SimpleSnake.left b.hom d.hom) := by unfold SimpleSnake.left; infer_instance
  intro h
  have eq := IsIso.hom_inv_id (SimpleSnake.left b.hom d.hom)
  exact id_nonzero (X (some a)) (eq.symm.trans ((congrArg (fun f => f ≫ inv (SimpleSnake.left b.hom d.hom)) h).trans (by simp)))

end
end TYSemigroups.TYChannels
