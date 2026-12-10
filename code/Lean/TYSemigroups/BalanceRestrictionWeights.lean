import TYSemigroups.BalanceClassification
import TYSemigroups.LocalBalancingRestriction
import TYSemigroups.ErasedEvaluationLinear

/-! The actual restriction of an ambient balancing keeps its red sign and
its local black coefficients, including on the local tensor unit. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding
universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D
local notation "G" => IdealRelabelling.sumInclusion I χ H
local notation "L" => ErasedWord.simpleSum J χ (τ := τ)
attribute [local instance] reducedMonoidal

/-- The ideal inclusion is linear on every entry of a finite matrix of diagrams. -/
instance sumInclusion_linear : (G).Linear k where
  map_smul {X Y} f r := by
    apply Mat_.hom_ext
    intro i j
    exact ((IdealRelabelling.includeIdeal I).functor χ τ H).map_smul r (f i j)

private theorem inclusion_simple (t : Option A) :
    (G).obj (L t) = balanceStrand I χ (τ := τ) (t.map I.incl) := by
  change (Mat_.embedding (Object D)).obj
    ⟨(IdealRelabelling.includeIdeal I).word (ErasedWord.rep (ErasedWord.strand t))⟩ = _
  rw [ErasedWord.rep_strand]
  rfl

/-- A restricted local component has the scalar determined by the original
ambient balancing. In particular the sign is read in the same coordinates. -/
theorem restrictBalance_simple (hc : ∀ s t : S, s*t=t*s) (c : (P).Braiding)
    (θ : Semigroupal.Balance c) (t : Option A) :
    (restrictBalance I χ hc c θ).val.hom.app (L t) =
      (balanceWeight I χ (parametersOfDiagram I χ H c) (diagramBalanceEquiv I χ H c θ)
        (t.map I.incl) : k) • 𝟙 _ := by
  apply (G).map_injective
  change (G).map ((restrictTwistIso I χ θ.val).hom.app (L t)) = _
  rw [restrictTwistIso_app, (G).map_smul]
  change _ = _ • (G).map (𝟙 (L t))
  rw [(G).map_id]
  let hasWeight (X : DiagramSum D) : Prop := θ.val.hom.app X =
    (balanceWeight I χ (parametersOfDiagram I χ H c) (diagramBalanceEquiv I χ H c θ)
      (t.map I.incl) : k) • 𝟙 X
  exact (congrArg hasWeight (inclusion_simple I χ (τ := τ) t)).mpr
    (diagramBalanceEquiv_simple I χ H c θ (t.map I.incl))

end TYSemigroups.Diagram.Braiding
