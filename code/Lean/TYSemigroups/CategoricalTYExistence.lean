import TYSemigroups.CategoricalTYNecessity
import TYSemigroups.TYDiagramFusionModel
import TYSemigroups.TYModelKernels

/-! # The categorical existence criterion of Theorem 4E.10
A realization quantifies over an actual category. Its fusion rules assert
isomorphisms of objects, including a biproduct for the red square. The
canonical witness uses the presented reduced diagrams and actual vertices. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
noncomputable section
universe c d u v

/-- The finite split semisimple, linear monoidal realization of (1A.1).
The simple representatives exhaust the category by finite direct sums.
Rigidity is not imposed on the input to the existence criterion. -/
structure Realization (A : Type u) (k : Type v) [Group A] [Fintype A] [Field k] where
  C : Type c
  [cat : Category.{d} C]
  [preadditive : Preadditive C]
  [linear : Linear k C]
  [kernels : HasKernels C]
  [biproducts : HasFiniteBiproducts C]
  [monoidal : MonoidalCategory C]
  [tensorAdditive : MonoidalPreadditive C]
  [tensorLinear : MonoidalLinear k C]
  [homFinite : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  strand : Option A → C
  [simple : ∀ t, Simple (strand t)]
  labels : ∀ {a b}, (strand a ≅ strand b) → a=b
  decomposes : ∀ M : C, ∃ (n : ℕ) (t : Fin n → Option A), Nonempty (M ≅ ⨁ fun i => strand (t i))
  unit : strand (some 1) ≅ 𝟙_ C
  blackBlack : ∀ a b : A, strand (some a) ⊗ strand (some b) ≅ strand (some (a*b))
  blackRed : ∀ a : A, strand (some a) ⊗ strand none ≅ strand none
  redBlack : ∀ a : A, strand none ⊗ strand (some a) ≅ strand none
  redSquare : strand none ⊗ strand none ≅ ⨁ fun a : A => strand (some a)

attribute [instance] Realization.cat Realization.preadditive Realization.linear Realization.monoidal
  Realization.tensorAdditive Realization.tensorLinear Realization.homFinite Realization.biproducts
  Realization.kernels Realization.simple

namespace Realization
variable {A : Type u} {k : Type v} [Fintype A] [Field k]

theorem necessary [Group A] [IsAlgClosed k] (M : Realization.{c,d} A k) :
    (∀ a b : A, a*b=b*a) ∧ (Fintype.card A : k) ≠ 0 :=
  comm_and_order (k:=k) M.strand M.blackBlack M.blackRed M.redBlack M.redSquare M.labels

section Model
variable [CommGroup A] (χ : TYBicharacter A k) (τ : k) (hτ : (Fintype.card A : k)*τ^2=1)
open Diagram Diagram.ErasedWord
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "V" => Mat_ (ErasedWord.Object D)

def diagram : Realization.{max 1 u,max u v} A k := by
  letI : Fact ((Fintype.card A : k)*τ^2=1) := ⟨hτ⟩
  letI := additiveMonoidalCategory J χ hτ
  letI := additiveMonoidalPreadditive J χ hτ
  letI := additiveMonoidalLinear J χ hτ
  letI := modelHasKernels χ (τ:=τ)
  exact {
    C := V, strand := simpleSum J χ (τ:=τ), homFinite := DiagramModel.finiteHom χ
    simple := DiagramModel.strand_simple χ, labels := DiagramModel.strand_labels χ
    decomposes := exists_simple_biproduct J χ hτ, unit := eqToIso (DiagramModel.unit_strand χ)
    blackBlack := DiagramModel.blackBlack χ, blackRed := DiagramModel.blackRed χ
    redBlack := DiagramModel.redBlack χ, redSquare := DiagramModel.redSquare χ }

/-- The existence witness is rigid using the constructed reversed words
and pairings on finite sums. -/
def diagramRigid : RigidCategory (diagram χ τ hτ).C :=
  groupIdealAdditiveRigid χ hτ

end Model

/-- Theorem 4E.10, existence half and its converse. This includes the
one-channel case. The necessity implication applies in every universe. -/
theorem nonempty_iff [Group A] [IsAlgClosed k] :
    Nonempty (Realization.{max 1 u,max u v} A k) ↔
      (∀ a b : A, a*b=b*a) ∧ (Fintype.card A : k) ≠ 0 := by
  constructor
  · rintro ⟨M⟩; exact M.necessary
  · rintro ⟨comm,hN⟩
    letI : CommGroup A := { (inferInstance : Group A) with mul_comm := comm }
    obtain ⟨χ,τ,hτ⟩ := (TYBicharacter.normalizedData_nonempty_iff A k).mpr hN
    exact ⟨diagram χ τ hτ⟩

end Realization
end
end TYSemigroups.TYChannels
