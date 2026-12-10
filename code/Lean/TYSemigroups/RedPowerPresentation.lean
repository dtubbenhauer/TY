import TYSemigroups.RedPresentation

/-! Theorem 6C.1 indexed directly by the number of red strands. -/
namespace TYSemigroups.Diagram.RedSites
open ClockPresentation CategoryTheory

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k) (χ : TYBicharacter A k)

/-- Place the Fourier operator on a boundary supplied as an arbitrary power of length at least two. -/
noncomputable def uOnPower (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) (x : A) :
    End (Object.mk (R := R) (Word.redPower n (by omega))) :=
  match n, hn, i with
  | d+2, _, i => u R χ d i x

variable (I) [Fintype S] {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ

include hτ in
/-- The presentation equivalence directly on the given boundary `Word.redPower n`. -/
noncomputable def powerPresentationEquiv (n : ℕ) (hn : 2 ≤ n) :
    Presented χ (n-1) ≃ₐ[k] End (Object.mk (R := D) (Word.redPower n (by omega))) :=
  match n, hn with
  | d+2, _ => presentationEquiv I χ hτ d

/-- The (i+1)-st generator maps to the specified Fourier diagram on the n-strand boundary. -/
@[simp] theorem powerPresentationEquiv_generator (n : ℕ) (hn : 2 ≤ n) (i : Fin (n-1)) (x : A) :
    powerPresentationEquiv I χ hτ n hn (generator χ i x) = uOnPower D χ n hn i x := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  exact presentationEquiv_generator I χ hτ d i x

include hτ in
/-- The ordered diagram basis for any stated red power with n ≥ 2. -/
noncomputable def powerOrderedBasis (n : ℕ) (hn : 2 ≤ n) :
    Basis (Fin (n-1) → A) k (End (Object.mk (R := D) (Word.redPower n (by omega)))) :=
  match n, hn with
  | d+2, _ => orderedBasis I χ hτ d

@[simp] theorem powerOrderedBasis_apply (n : ℕ) (hn : 2 ≤ n) (v : Fin (n-1) → A) :
    powerOrderedBasis I χ hτ n hn v = (List.ofFn fun i => uOnPower D χ n hn i (v i)).prod := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  exact orderedBasis_apply I χ hτ d v

end TYSemigroups.Diagram.RedSites
