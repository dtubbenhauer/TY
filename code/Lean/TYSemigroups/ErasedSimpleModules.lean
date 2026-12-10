import TYSemigroups.ErasedMixedDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleModule.Basic

/-! The degree-zero clause of Proposition 6D.4. The boundary of the algebra
and of its column is the empty list in the global-unit-erased category. -/

open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- The endomorphism algebra of the empty word. Its regular left module is the column
from the global unit, which is the same empty diagram boundary. -/
abbrev emptyEnd := End (Object.mk (R := D) ([] : ErasedWord S))

include hτ in
open scoped Classical in
/-- Among all simple labels, only the global unit occurs at the empty boundary. -/
theorem emptyColumn_finrank (t : Option S) :
    Module.finrank k (Hom D (strand t) []) = if t = some 1 then 1 else 0 := by
  change Module.finrank k (Diagram.Hom D (rep (strand t)) (.one (some 1))) = _
  rw [rep_strand, Diagram.mixedWord_finrank I χ τ hτ]
  cases t <;> simp [mixedHomDimension]

include hτ in
theorem emptyEnd_finrank : Module.finrank k (emptyEnd I χ (τ := τ)) = 1 := by
  change Module.finrank k (Hom D [] []) = 1
  rw [mixedWord_finrank I χ τ hτ]
  simp [mixedHomDimension]

include hτ in
/-- The algebra equivalence to scalars takes the identity diagram to one. -/
noncomputable def emptyEndEquiv : emptyEnd I χ (τ := τ) ≃ₐ[k] k := by
  let B := emptyEnd I χ (τ := τ)
  have hd : Module.finrank k B = 1 := emptyEnd_finrank I χ hτ
  letI : FiniteDimensional k B := .of_finrank_eq_succ hd
  let e := LinearEquiv.ofFinrankEq k B (show Module.finrank k k = Module.finrank k B by simp [hd])
  exact (AlgEquiv.ofBijective (Algebra.ofId k B) (bijective_algebraMap_of_linearEquiv e)).symm

/-- Scalar coordinates carry the postcomposition action to ordinary multiplication in the field. -/
theorem emptyEndEquiv_smul (f v : emptyEnd I χ (τ := τ)) :
    emptyEndEquiv I χ hτ (f • v) = emptyEndEquiv I χ hτ f * emptyEndEquiv I χ hτ v :=
  map_mul _ _ _

omit [Fintype S] in
/-- On the empty-boundary column, multiplication is postcomposition. -/
theorem empty_smul_eq_postcompose (f v : emptyEnd I χ (τ := τ)) :
    f • v = compQ D v f := rfl

include hτ in
theorem emptyColumn_simple : IsSimpleModule (emptyEnd I χ (τ := τ)) (emptyEnd I χ (τ := τ)) :=
  is_simple_module_of_finrank_eq_one (emptyEnd_finrank I χ hτ)

private theorem regular_exhausts (B : Type*) [Ring B] [IsSimpleModule B B]
    (M : Type*) [AddCommGroup M] [Module B M] [IsSimpleModule B M] :
    Nonempty (M ≃ₗ[B] B) := by
  letI : Nontrivial M := IsSimpleModule.nontrivial B M
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  let F := LinearMap.toSpanSingleton B M v
  have hF : F ≠ 0 := by
    intro h
    exact hv (by simpa [F] using LinearMap.congr_fun h 1)
  exact ⟨(LinearEquiv.ofBijective F (F.bijective_of_ne_zero hF)).symm⟩

include hτ in
/-- Every simple module in degree zero is isomorphic to the single global-unit column. -/
theorem emptyColumn_exhausts (M : Type*) [AddCommGroup M] [Module (emptyEnd I χ (τ := τ)) M]
    [IsSimpleModule (emptyEnd I χ (τ := τ)) M] :
    Nonempty (M ≃ₗ[emptyEnd I χ (τ := τ)] emptyEnd I χ (τ := τ)) := by
  letI := emptyColumn_simple I χ hτ
  exact regular_exhausts (emptyEnd I χ (τ := τ)) M

end TYSemigroups.Diagram.ErasedWord
