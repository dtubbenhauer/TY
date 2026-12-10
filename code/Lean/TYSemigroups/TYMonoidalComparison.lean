import TYSemigroups.TYAssocComparison
import TYSemigroups.TYCoherenceUnit
import TYSemigroups.TYTensorExtension
import TYSemigroups.TYReindex
import TYSemigroups.TYTableRelabelling

/-! # Realizing a common TY associator table as a monoidal equivalence

The tensor comparison on two strands takes each channel to its namesake.
On sums its matrix is determined by naturality at the summand inclusions.
-/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v w
variable {A : Type u} {B : Type w} {k : Type v}
  [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k)

/-- A strong monoidal structure on the specific additive equivalence of
r13. Its sole compatibility hypothesis compares the eight scalar tables
of the chosen vertices. -/
def monoidalOfTable (h : M.associatorTable = N.associatorTable) :
    (M.additiveEquivalence N).functor.CoreMonoidal :=
  Coherence.coreMonoidalOfStrands M.strandResolution _
    (M.extendBinary N (M.binaryComparison N)) (fun f g => M.extendBinary_natural N _ f g)
    (M.unitComparison N) (M.simple_associativity_of_table N _ (fun f g => M.extendBinary_natural N _ f g)
      (M.extendBinary_strand N _) h)

theorem monoidalOfTable_strand (h : M.associatorTable = N.associatorTable) (a b : Option A) :
    (M.monoidalOfTable N h).μIso (M.strand a) (M.strand b) = M.binaryComparison N a b :=
  M.extendBinary_strand N _ a b

/-- With unit-normalized vertices the monoidal equivalence has exactly the
specified unit isomorphism on the identity-labelled strand. -/
theorem monoidalOfTable_unit (h : M.associatorTable = N.associatorTable)
    (hm : BlackAssociator.UnitVertices (fun a : A => M.strand (some a)) (M.strand none)
      M.blackBlack M.blackRed M.redBlack M.unit)
    (hn : BlackAssociator.UnitVertices (fun a : A => N.strand (some a)) (N.strand none)
      N.blackBlack N.blackRed N.redBlack N.unit) :
    (M.monoidalOfTable N h).εIso = M.unitComparison N :=
  coreMonoidalOfVertices_unit M N hm hn _

variable [Group B] [Fintype B] (D : Realization.{c',d'} B k) (f : A ≃* B)

/-- Relabelling transforms the categorical recoupling table itself. -/
theorem associatorTable_reindex :
    (D.reindex f).associatorTable = D.associatorTable.relabel f := by
  apply VertexGauge.RawCoefficients.ext_entries
  intro a b c t e j
  rw [VertexGauge.RawCoefficients.relabel_entry]
  exact raw_entry_reindex D f a b c t e j

/-- An explicit equivalence of actual categories with different label sets
whose recoupling tables agree via a group isomorphism. -/
def monoidalOfRelabelledTable (h : M.associatorTable = D.associatorTable.relabel f) :
    (M.additiveEquivalence (D.reindex f)).functor.CoreMonoidal :=
  M.monoidalOfTable _ (h.trans (associatorTable_reindex D f).symm)

end
end TYSemigroups.TYChannels.Realization
