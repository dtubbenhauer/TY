import TYSemigroups.BraidClosureIsing
import TYSemigroups.BraidClosureHopf
import TYSemigroups.QuadraticCoordinateBraidings
import TYSemigroups.Examples.KleinRibbonClosures
import TYSemigroups.Examples.KleinTransparency
import TYSemigroups.Examples.HopfMatrix

/-! A downstream project using the public API without private implementation lemmas. -/
open TYSemigroups CategoryTheory
namespace ClosureClient

open Diagram ComplexOrderTwo Examples

/-- The negative Hopf closure uses two inverse crossings. -/
theorem negative_ising_hopf : IsingClosure.H (-2) = 0 := by
  rw [show (-2:ℤ)=4*(-1)+2 by decide]
  exact IsingClosure.vanishes_four_mul_add_two (-1)

/-- At arbitrary negative writhe the formula uses inverse powers in the field. -/
theorem negative_ising_power (m : ℕ) :
    IsingClosure.H (-(m : ℤ)) =
      (BraidingOutsideIdeal.beta : ℂ)^(-(m:ℤ)) * (1 + Complex.I^(-(m:ℤ))) :=
  IsingClosure.integer_closure _

theorem trefoil_unknot_ratio :
    ((BraidingOutsideIdeal.beta : ℂ)^3 * IsingClosure.H 3) / sqrtTwo = -1 :=
  IsingClosure.trefoil_value

section LocalHopf
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Field k]
    [Fintype A] [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "D₀" => globalRelations J χ τ
attribute [local instance] Braiding.reducedMonoidal

/-- A black channel with trivial diagonal character has trivial monodromy
against every local finite sum, including when the ambient semigroup has no unit. -/
theorem transparency (c : (additiveSemigroupal D).Braiding) (a : A)
    (ha : χ.value a a = 1) (Y : Mat_ (ErasedWord.Object D₀)) :
    Hopf.monodromy I χ c (ErasedWord.simpleSum J χ (τ := τ) (some a)) Y = 𝟙 _ :=
  (Hopf.black_transparent_iff I χ c a).mpr ha Y

end LocalHopf

theorem distinguishes_braidings :
    KleinRibbon.H .alternating 2 = 4 ∧ KleinRibbon.H .signedAlternating 2 = -4 ∧
    KleinRibbon.H .diagonal 2 = 0 :=
  ⟨KleinRibbon.hopf_table .alternating, KleinRibbon.hopf_table .signedAlternating,
    KleinRibbon.hopf_table .diagonal⟩

theorem full_hopf_determinant : HopfMatrix.matrix.det = -8 := HopfMatrix.determinant

theorem diagonal_transparency (a : KleinRibbon.A) :
    KleinRibbon.transparent .diagonal (some a) ↔ a = 1 ∨ a = KleinRibbon.xy :=
  KleinRibbon.transparent_black .diagonal a

section Coordinates
open QuadraticCoordinates
variable {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) (hs : B.IsSymm) (hu : IsUnit B)

theorem coordinate_uniqueness (Q : (QuadraticCoordinates.bicharacter B hs hu).Refinement) :
    ∃! ℓ : Bits n, ∀ a : Labels n, Q.q a = formula B ℓ a.toAdd :=
  existsUnique_formula B hs hu Q

theorem count_at_fixed_refinement {τ : ℂ} (H : (Fintype.card (Labels n) : ℂ) * τ^2=1)
    (ℓ : Bits n) :
    Nat.card {β : ℂˣ // (β : ℂ)^2 = τ * (refinement B hs hu ℓ).gauss} = 2 :=
  two_beta_choices B hs hu H ℓ

end Coordinates

#check Hopf.link_black_black
#check Hopf.link_black_red
#check Hopf.link_red_black
#check Hopf.link_red_red_alternating
#check BraidClosure.power_expansion
#check BraidClosure.closure_eq_value
#check BraidClosure.closePair_eq_trace
#check BraidClosure.hopf_eq_two
#check BraidClosure.value_mod_four
#check BraidClosure.trefoil_diagram
#check QuadraticCoordinates.diagramEquiv
#check QuadraticCoordinates.coordinate_red_crossing
#check QuadraticCoordinates.coordinate_red_twist

end ClosureClient
