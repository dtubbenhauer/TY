import TYSemigroups.BinarySpectrum
import TYSemigroups.Examples.BraidingOutsideIdeal
import TYSemigroups.Example5E4
import TYSemigroups.RedSimpleClassification

/-! Examples 6D.5 and 6D.6. In the two-block algebra the first coordinate
is the local identity channel, the second the nonidentity channel. -/
open CategoryTheory
namespace TYSemigroups.Examples.SmallRedBlocks
open Diagram Diagram.RedPath Diagram.RedBlocks Diagram.RedSites ComplexOrderTwo
open scoped AdjoinedUnit
noncomputable section

abbrev Mat (k : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) k

private def pairCoordinates (k M : Type*) [Field k] [Ring M] [Algebra k M] :
    (C₂ → M) ≃ₐ[k] M × M where
  toFun f := (f 1, f g)
  invFun z a := if a = 1 then z.1 else z.2
  left_inv f := by
    funext a
    rcases cases_eq a with rfl | rfl <;> simp [g_ne_one]
  right_inv z := by simp [g_ne_one]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section Two
variable {S k : Type*} [Semigroup S] [Fintype S] [Field k]
  (I : GroupIdeal C₂ S) (χ : TYBicharacter C₂ k) {τ : k}
  (H : (Fintype.card C₂ : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ

/-- All odd powers, including the single strand. -/
def oddTwoBlock (r : ℕ) :
    End (Object.mk (R := D) (oddWord r)) ≃ₐ[k] Mat k (2^r) :=
  oddCardEquiv I χ τ H r

/-- Two ambient root blocks, ordered by `I.incl 1` followed by `I.incl g`. -/
def evenTwoBlocks (r : ℕ) (hr : 1 ≤ r) :
    End (Object.mk (R := D) (Word.redPower (2*r) (by omega))) ≃ₐ[k]
      Mat k (2^(r-1)) × Mat k (2^(r-1)) := by
  cases r with
  | zero => omega
  | succ r => exact (evenCardEquiv I χ τ H r).trans (pairCoordinates k _)

include H in
theorem two_column_sizes (r : ℕ) (hr : 1 ≤ r) :
    Module.finrank k (RedCells.Column D (oddWord r) none) = 2^r ∧
    ∀ t : C₂, Module.finrank k (RedCells.Column D (Word.redPower (2*r) (by omega))
        (some (I.incl t))) = 2^(r-1) :=
  ⟨RedCells.odd_simple_finrank I χ τ H r, RedCells.even_simple_finrank I χ τ H r hr⟩

include H in
/-- In even degree an arbitrary simple module is a column at exactly one
of the two visible roots. -/
theorem even_two_simple_columns (r : ℕ) (M : Type*) [AddCommGroup M]
    [Module (End (Object.mk (R := D) (evenWord r))) M]
    [IsSimpleModule (End (Object.mk (R := D) (evenWord r))) M] :
    let K := End (Object.mk (R := D) (evenWord r))
    let isColumn := fun t : C₂ =>
      Nonempty (RedCells.Column D (evenWord r) (some (I.incl t)) ≃ₗ[K] M)
    (isColumn 1 ∨ isColumn g) ∧ ¬(isColumn 1 ∧ isColumn g) := by
  obtain ⟨t, ht, unique⟩ := RedCells.even_simple_classification I χ τ H r M
  constructor
  · rcases cases_eq t with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht
  · rintro ⟨h₁, hg⟩
    exact g_ne_one ((unique g hg).trans (unique 1 h₁).symm)

/-- The product coordinates on the endomorphism algebra of the red square. -/
def squareTwoBlocks : B D 0 ≃ₐ[k] k × k :=
  (BlackStrand.binarySpectrum I χ H).trans (pairCoordinates k k)

/-- The actual two coupons are the two coordinate idempotents, in the
same order as the pair of simple summands. -/
theorem squareTwoBlocks_projectors :
    squareTwoBlocks I χ H (binary D 1) = (1, 0) ∧
    squareTwoBlocks I χ H (binary D g) = (0, 1) := by
  classical
  simp [squareTwoBlocks, pairCoordinates, g_ne_one, Ne.symm g_ne_one]

include H in
theorem squareTwo_resolution :
    binary D 1 + binary D g = 1 ∧ ∀ a b : C₂,
      binary D a * binary D b = if a = b then binary D a else 0 := by
  let e := squareTwoBlocks I χ H
  have z := squareTwoBlocks_projectors I χ H
  refine ⟨e.injective ?_, fun a b => ?_⟩
  swap
  · by_cases hab : a = b <;> simpa only [hab, if_true, if_false] using binary_mul D a b
  rw [map_add, map_one]
  change squareTwoBlocks I χ H _ + squareTwoBlocks I χ H _ = _
  rw [z.1, z.2]
  exact Prod.ext (add_zero _) (zero_add _)

end Two

/-- Compare the diagram algebra with the endomorphisms of its actual
evaluated object in the additive target C_S. -/
private def targetToDiagram {A S k : Type*} [CommGroup A] [Fintype A] [Semigroup S]
    [Fintype S] [Field k] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2=1) (w : Word S) :
    let X := Object.mk (R := globalRelations I χ τ) w
    End ((fixedBlockFunctor I χ τ H).obj X) ≃ₐ[k] End X := by
  let F := fixedBlockFunctor I χ τ H
  let X := Object.mk (R := globalRelations I χ τ) w
  let E : End X ≃ₗ[k] End (F.obj X) := LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := X))
    ⟨F.map_injective, F.map_surjective⟩
  exact (AlgEquiv.ofLinearEquiv E (F.map_id X) (fun f g => F.map_comp g f)).symm

section Doubled
local notation "J" => BraidingOutsideIdeal.ideal
local notation "H" => normalization sqrtTwo_sq
local notation "F" => fixedBlockFunctor J bicharacter sqrtTwo⁻¹ H

/-- The doubled semigroup of Example 5A.3, in the additive target itself. -/
def doubledOdd (r : ℕ) :
    End ((F).obj ⟨oddWord r⟩) ≃ₐ[ℂ] Mat ℂ (2^r) :=
  (targetToDiagram J bicharacter H _).trans (oddTwoBlock J bicharacter H r)

def doubledEven (r : ℕ) (hr : 1 ≤ r) :
    End ((F).obj ⟨Word.redPower (2*r) (by omega)⟩) ≃ₐ[ℂ]
      Mat ℂ (2^(r-1)) × Mat ℂ (2^(r-1)) :=
  (targetToDiagram J bicharacter H _).trans (evenTwoBlocks J bicharacter H r hr)

end Doubled

section Group
variable {k : Type*} [Field k] (χ : TYBicharacter C₂ k) {τ : k}
  (H : (Fintype.card C₂ : k) * τ^2=1)
local notation "J" => GroupIdeal.whole C₂
local notation "D" => globalRelations J χ τ

/-- The two-element group as ambient monoid, over the given ground field. -/
def groupOdd (r : ℕ) : End (Object.mk (R := D) (oddWord r)) ≃ₐ[k] Mat k (2^r) :=
  oddTwoBlock J χ H r

def groupEven (r : ℕ) (hr : 1 ≤ r) :
    End (Object.mk (R := D) (Word.redPower (2*r) (by omega))) ≃ₐ[k]
      Mat k (2^(r-1)) × Mat k (2^(r-1)) :=
  evenTwoBlocks J χ H r hr

end Group

section Singleton
variable {S k : Type*} [Semigroup S] [Fintype S] [Field k]
  (I : GroupIdeal Example5E4.A S) (χ : TYBicharacter Example5E4.A k) {τ : k}
  (H : (Fintype.card Example5E4.A : k) * τ^2=1)
local notation "D" => globalRelations I χ τ

omit [Fintype S] in
/-- The unique red-red channel has ambient label `I.incl 1`. -/
theorem singleton_projector : binary D 1 = 1 ∧ binary D 1 * binary D 1 = 1 := by
  have he : binary D 1 = 1 := by
    simpa [binary] using (ThreeRedTrees.binary_complete D)
  exact ⟨he, by rw [he, one_mul]⟩

/-- Every positive red power over a singleton ideal has scalar endomorphism
algebra, including when the ambient semigroup has no unit. -/
def singletonPower (n : ℕ) (hn : 0 < n) :
    End (Object.mk (R := D) (Word.redPower n hn)) ≃ₐ[k] k := by
  let K := End (Object.mk (R := D) (Word.redPower n hn))
  have hd : Module.finrank k K = 1 := by
    simpa [Example5E4.A] using finrank_end_redPower I χ τ H n hn
  letI : Nontrivial K := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  apply AlgEquiv.symm
  apply AlgEquiv.ofBijective (Algebra.ofId k K)
  refine ⟨(algebraMap k K).injective, fun f => ?_⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).mp hd f
  exact ⟨c, by simpa only [Algebra.smul_def, mul_one] using hc⟩

end Singleton

/-- For the idempotent monoid the unique projector factors through the
local e-strand, which is distinct from the global unit. -/
theorem idempotentMonoid_channel (k : Type*) [Field k] (τ : k) :
    let D := globalRelations Example5E4.groupIdeal (Example5E4.bicharacter k) τ
    Example5E4.groupIdeal.incl 1 = Example5E4.e ∧ Example5E4.e ≠ 1 ∧ binary D 1 = 1 :=
  ⟨rfl, Example5E4.e_ne_one, (singleton_projector Example5E4.groupIdeal (Example5E4.bicharacter k) (τ := τ)).1⟩

/-- The E₂ example with the local channel e, for both τ²=1 choices. -/
def idempotentMonoidPower (k : Type*) [Field k] {τ : k} (h : τ^2=1) (n : ℕ) (hn : 0<n) :
    End (Object.mk (R := globalRelations Example5E4.groupIdeal (Example5E4.bicharacter k) τ)
      (Word.redPower n hn)) ≃ₐ[k] k :=
  singletonPower Example5E4.groupIdeal (Example5E4.bicharacter k) (by simpa [Example5E4.A] using h) n hn

end
end TYSemigroups.Examples.SmallRedBlocks
