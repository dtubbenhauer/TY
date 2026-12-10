import TYSemigroups.BraidingRedDetermination

/-! Spectral coordinates for *every* two-red endomorphism. The map from
functions uses only the splitting and fusion projectors. Surjectivity is a
consequence of the clock presentation in degree two, independently of a braiding. -/

namespace TYSemigroups.Diagram.BlackStrand

open RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- On any presentation the projectors evaluate functions by a unital algebra map. -/
noncomputable def diagonalAlgHom : (A → k) →ₐ[k] B R 0 :=
  AlgHom.ofLinearMap
    { toFun := diagonal R
      map_add' := fun f g => by simp only [diagonal, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => (diagonal_smul R r f).symm }
    (diagonal_one R) (fun f g => (diagonal_mul R f g).symm)

@[simp] theorem diagonalAlgHom_apply (f : A → k) : diagonalAlgHom R f = diagonal R f := rfl

open scoped Classical in
theorem diagonal_single (a : A) : diagonal R (Pi.single a (1 : k)) = binary R a := by
  classical
  simp [diagonal, Pi.single_apply, ite_smul]

variable [Fintype S] (I) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ

include H in
/-- Every binary diagram is determined by a family of channel eigenvalues. -/
theorem diagonal_surjective : Function.Surjective (diagonal D) := by
  change Function.Surjective (diagonalAlgHom D)
  apply (AlgHom.range_eq_top _).mp
  apply top_unique
  rw [← diagram_generates I χ H 0]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i,x⟩,rfl⟩
  obtain rfl : i = 0 := Fin.ext (by omega)
  exact ⟨χ.value x, diagonal_clock D χ x⟩

/-- Pointwise operations in the field are the algebra operations in End(mm),
through the actual projector evaluation. No braiding is required. -/
noncomputable def binarySpectrumEquiv : (A → k) ≃ₐ[k] B D 0 :=
  AlgEquiv.ofBijective (diagonalAlgHom D) ⟨diagonal_injective I χ H, diagonal_surjective I χ H⟩

@[simp] theorem binarySpectrumEquiv_apply (f : A → k) :
    binarySpectrumEquiv I χ H f = diagonal D f := rfl

/-- The spectrum of an arbitrary two-red diagram in its named fusion channels. -/
noncomputable def binarySpectrum : B D 0 ≃ₐ[k] (A → k) := (binarySpectrumEquiv I χ H).symm

@[simp] theorem binarySpectrum_diagonal (f : A → k) :
    binarySpectrum I χ H (diagonal D f) = f := (binarySpectrumEquiv I χ H).symm_apply_apply f

@[simp] theorem diagonal_binarySpectrum (z : B D 0) :
    diagonal D (binarySpectrum I χ H z) = z := (binarySpectrumEquiv I χ H).apply_symm_apply z

/-- Cutting any two-red diagram against a named projector reads its spectral coordinate. -/
theorem mul_binary_eq_spectrum (z : B D 0) (a : A) :
    z * binary D a = (binarySpectrum I χ H z a) • binary D a := by
  conv_lhs => rw [← diagonal_binarySpectrum I χ H z]
  exact diagonal_mul_binary D _ a

/-- The action on the channel determines that eigenvalue uniquely. -/
theorem spectrum_eq_iff (z : B D 0) (a : A) (r : k) :
    binarySpectrum I χ H z a = r ↔ z * binary D a = r • binary D a := by
  rw [mul_binary_eq_spectrum I χ H]
  exact (smul_left_injective k (binary_ne_zero I χ H a)).eq_iff.symm

open scoped Classical in
@[simp] theorem binarySpectrum_projector (a : A) :
    binarySpectrum I χ H (binary D a) = Pi.single a (1 : k) := by
  rw [← diagonal_single D a, binarySpectrum_diagonal]

@[simp] theorem binarySpectrum_clock (x : A) :
    binarySpectrum I χ H (u D χ 0 0 x) = χ.value x := by
  rw [← diagonal_clock, binarySpectrum_diagonal]

/-- Spectrum of a red crossing extracted from an actual ambient braiding. -/
theorem binarySpectrum_redCrossing (c : (additiveSemigroupal D).Braiding) :
    binarySpectrum I χ H (Braiding.redCrossing I χ c) = fun a =>
      ((Braiding.parametersOfDiagram I χ H c).β : k) / ((Braiding.parametersOfDiagram I χ H c).q a : k) := by
  rw [Braiding.redCrossing_eq_sum I χ H c]
  exact binarySpectrum_diagonal I χ H _

end TYSemigroups.Diagram.BlackStrand
