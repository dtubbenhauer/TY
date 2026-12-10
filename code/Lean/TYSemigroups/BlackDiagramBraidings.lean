import TYSemigroups.BlackTwistedBraidings
import TYSemigroups.BlackWeightedEquivalence
import TYSemigroups.BlackReducedSums
import TYSemigroups.BraidingTransport

/-! # All braidings on multiplication diagrams (Proposition 2F.8)
The scalar read from a crossing is attached to the actual path which fuses
and then splits the two reversed black strands. -/
open CategoryTheory
namespace TYSemigroups.BlackPresentation
open Semigroupal BlackGraded BlackGraded.Crossings
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k] (ω : S → S → S → kˣ)
    (hω : BlackCocycle.IsCocycle ω)

local notation "P" => Weighted.wordCategory ω hω
local notation "E" => Weighted.evaluationEquivalence ω hω
local notation "F" => Weighted.evaluation ω hω

def wordBraidingEquiv : (P).Braiding ≃ Crossings.Data ω :=
  (E).braidingEquiv.symm.trans (lineEquiv ω hω)

def additiveBraidingEquiv :
    ((P).onSums (Weighted.tensorBiadditive ω hω)).Braiding ≃ Crossings.Data ω :=
  (braidingOnSumsEquiv (Weighted.tensorBiadditive ω hω)).symm.trans (wordBraidingEquiv ω hω)

def oneStrand (s : S) : Weighted.Object ω hω := ⟨Word.one s,rfl⟩

/-- Fuse the two inputs. Identify the product using commutativity, then split
the result into the reversed output strands. -/
def crossingPath {r s : S} (h : r*s=s*r) :
    Walk ((Word.one r).join (Word.one s)) ((Word.one s).join (Word.one r)) :=
  (merge (.first r s [])).append ((Walk.transport (congrArg Word.one h)).append (split (.first s r [])))

private theorem comparison_one (r s : S) :
    ((E).comparison.μ (oneStrand ω hω r) (oneStrand ω hω s)).hom.val = 1 := by
  change ((tensorComparison ω _ _).hom ≫ (evaluation k).map (𝟙 _)).val = 1
  rw [(evaluation k).map_id]
  change (↑((1 : kˣ)⁻¹) : k) * 1 = 1
  simp

/-- The crossing classified by b is b(r,s) times the specified composition
of actual fusion and splitting vertices in the original weighted quotient. -/
theorem crossing_fuse_split (c : (P).Braiding) (r s : S) :
    (c.app (oneStrand ω hω r) (oneStrand ω hω s)).hom =
      (((wordBraidingEquiv ω hω c).b r s : k) •
      Weighted.diagram ω (crossingPath ((wordBraidingEquiv ω hω c).comm r s))) := by
  let d := wordBraidingEquiv ω hω c
  let l := ofData ω hω d
  have hc : (E).pullBraiding l = c := (wordBraidingEquiv ω hω).symm_apply_apply c
  have h := congrArg Subtype.val ((E).pull_app l.toCrossing (oneStrand ω hω r) (oneStrand ω hω s))
  simp only [Line.scalar_comp, comparison_one, one_mul, mul_one] at h
  have hh : ((F).map (c.app (oneStrand ω hω r) (oneStrand ω hω s)).hom).val = (d.b r s : k) := by
    rw [← hc]
    exact h
  apply (F).map_injective
  apply Subtype.ext
  rw [hh,Functor.map_smul]
  change (d.b r s : k) = (d.b r s : k) * ((F).map (X := (P).tensor (oneStrand ω hω r) (oneStrand ω hω s))
    (Y := (P).tensor (oneStrand ω hω s) (oneStrand ω hω r)) (Weighted.diagram ω (crossingPath (d.comm r s)))).val
  rw [Weighted.evaluation_diagram]
  simp [crossingPath,Weighted.mergeWeight,Weighted.atSite]

/-- The normalized monoid version classifies actual mathlib braidings
(including unit compatibility) on sums of globally reduced words. -/
def reducedBraidingEquiv {M : Type*} [Monoid M] (η : M → M → M → kˣ)
    (hη : BlackCocycle.IsCocycle η) (hn : BlackCocycle.Normalized η) :
    letI := Reduced.additiveMonoidalCategory η hη hn
    BraidedCategory (Mat_ (Reduced.Object η hη)) ≃ Crossings.Data η := by
  letI := Reduced.additiveMonoidalCategory η hη hn
  exact (Semigroupal.braidingMonoidalEquiv).symm.trans
    ((Reduced.additiveEquivalence η hη hn).braidingEquiv.symm.trans (gradedBraidingEquiv η hη))

end
end TYSemigroups.BlackPresentation
