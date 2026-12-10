import TYSemigroups.FirstSiteCriterion
import TYSemigroups.ClockMembership
import TYSemigroups.RedCrossingExtension
import TYSemigroups.ReducedBraidingRedDetermination
import TYSemigroups.Examples.BlackStrandOutside
import TYSemigroups.Examples.BlackStrandRanks

open TYSemigroups TYSemigroups.Diagram

example {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
    (n : ℕ) (hn : 2 ≤ n) (X : Set S) :
    Algebra.adjoin k (Set.range (BlackStrand.positiveCrossingOnPower I χ c n hn) ∪
      BlackStrand.firstSpectatorOnPower I χ H c n hn '' X) = ⊤ ↔
      Subgroup.closure (insert (BlackStrand.characteristicLabel I χ H c) (I.retraction '' X)) = ⊤ :=
  BlackStrand.power_generation_criterion I χ H c n hn X

#check BlackStrand.spectator_eq_clock
#check BlackStrand.orderedBasis_mem_firstSiteBraidAlgebra_iff
#check BlackStrand.power_redBraids_generate_iff
#check TYSemigroups.Examples.BraidingOutsideIdeal.outside_spectator_eq

#check BlackStrand.powerBraidAlgebraOrderIso
#check TYSemigroups.Examples.BlackStrandAccess.three_strand_dimensions

open TYSemigroups.Examples.BlackStrandAccess in
example : Module.finrank ℂ (accessible false parameters 3 (by decide)) = 10 :=
  three_strand_dimensions.1

example {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
    (z : RedSites.B (globalRelations I χ τ) 0) (a : A)
    (hz : z * RedSites.binary (globalRelations I χ τ) a = 0) :
    ¬ ∃ c : (additiveSemigroupal (globalRelations I χ τ)).Braiding, Braiding.redCrossing I χ c = z :=
  Braiding.no_braiding_of_zero_channel I χ H z a hz

#check Braiding.existsUnique_braiding_of_redCoupon_iff
#check Braiding.diagramBraidingEquivAdmissibleRed
#check Braiding.reducedRedCrossing_injective

#check Braiding.existsUnique_reducedBraiding_of_redCoupon_iff
#check Braiding.reducedBraidingEquivAdmissibleRed
