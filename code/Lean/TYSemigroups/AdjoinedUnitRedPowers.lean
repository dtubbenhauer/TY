import TYSemigroups.AdjoinedUnitMonoidal
import TYSemigroups.ErasedMixedAbsorption
import TYSemigroups.RedPathCoordinates

/-! The old component of every positive pure-red power is the original
reduced diagram word. The comparison matches *every* prefix channel; no
choice of a bijection between equally large sets of trees is required. -/
open CategoryTheory
namespace TYSemigroups.AdjoinedUnit

open Diagram Diagram.RedPath
open scoped AdjoinedUnit
universe u v
variable {A : Type u} {k : Type v} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k}
local notation "J" => ideal A
local notation "G₀" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "D₀" => globalRelations G₀ χ τ
local notation "ι" => oldLabel A

/-- Both odd red roots have exactly the same sequence of black labels at
the even prefixes, in the paper's left-to-right order. -/
noncomputable def oddRedOldPaths (r : ℕ) (t : Option A) :
    (fixedComb D).Index (oddWord r) (ι t) ≃ (fixedComb D₀).Index (oddWord r) t := by
  cases t with
  | none => exact (oddIndexEquiv D r).symm.trans (oddIndexEquiv D₀ r)
  | some a =>
    letI := odd_other_empty D r (ι (some a)) (by simp [oldLabel])
    letI := odd_other_empty D₀ r (some a) (by simp)
    exact Equiv.equivOfIsEmpty _ _

/-- At even length the old output label is retained separately from the
free prefix channels. There is no red-root channel on either side. -/
noncomputable def evenRedOldPaths (r : ℕ) (t : Option A) :
    (fixedComb D).Index (evenWord r) (ι t) ≃ (fixedComb D₀).Index (evenWord r) t := by
  cases t with
  | none =>
    change (fixedComb D).Index (evenWord r) none ≃ _
    letI := even_other_empty D r none (by simp)
    letI := even_other_empty D₀ r none (by simp)
    exact Equiv.equivOfIsEmpty _ _
  | some a => exact (evenIndexEquiv D r a).symm.trans (evenIndexEquiv D₀ r a)

theorem oddRedOldPaths_prefix (r : ℕ) (a : Fin r → A) :
    oddRedOldPaths χ (τ := τ) r none (oddIndexEquiv D r a) = oddIndexEquiv D₀ r a :=
  congrArg (oddIndexEquiv D₀ r) ((oddIndexEquiv D r).symm_apply_apply a)

theorem evenRedOldPaths_prefix (r : ℕ) (t : A) (a : Fin r → A) :
    evenRedOldPaths χ (τ := τ) r (some t) (evenIndexEquiv D r t a) = evenIndexEquiv D₀ r t a :=
  congrArg (evenIndexEquiv D₀ r t) ((evenIndexEquiv D r t).symm_apply_apply a)

noncomputable def redPowerOldPaths (n : ℕ) (hn : 0 < n) (t : Option A) :
    (fixedComb D).Index (ErasedWord.rep (ErasedWord.redPower (WithOne A) n)) (ι t) ≃
      (fixedComb D₀).Index (ErasedWord.rep (ErasedWord.redPower A n)) t := by
  rw [ErasedWord.rep_redPower n hn, ErasedWord.rep_redPower n hn]
  generalize hhalf : (n-1)/2 = r
  by_cases p : n%2 = 1
  · have h : n = 2*r+1 := by omega
    subst n
    exact oddRedOldPaths χ (τ := τ) r t
  · have h : n = 2*r+2 := by omega
    subst n
    exact evenRedOldPaths χ (τ := τ) r t

variable (H : (Fintype.card A : k)*τ^2 = 1)
local notation "E₀" => ErasedWord.evaluationEquivalence G₀ χ τ H
local notation "E" => ErasedWord.evaluationEquivalence J χ τ H
local notation "L" => Mat_.embedding (ErasedWord.Object D)
local notation "L₀" => Mat_.embedding (ErasedWord.Object D₀)

/-- The second component of the evaluated red power, in the old diagram
category itself. The coordinate comparison identifies its splitting trees
by their sequence of prefix labels. -/
noncomputable def vecPlusTY_redPower_oldIso (n : ℕ) (hn : 0 < n) :
    ((vecPlusTY χ H).functor.obj ((L).obj ⟨ErasedWord.redPower (WithOne A) n⟩)).2 ≅
      (L₀).obj ⟨ErasedWord.redPower A n⟩ := by
  let U := ErasedWord.redPower (WithOne A) n
  let V := ErasedWord.redPower A n
  let π := (split A k) ⋙ CategoryTheory.Prod.snd _ _
  let big := (additiveEvaluation_embedding J χ τ H).app ⟨ErasedWord.rep U⟩
  let small := (additiveEvaluation_embedding G₀ χ τ H).app ⟨ErasedWord.rep V⟩
  let middle : π.obj ((fixedBlockFunctor J χ τ H).obj ⟨ErasedWord.rep U⟩) ≅
      (fixedBlockFunctor G₀ χ τ H).obj ⟨ErasedWord.rep V⟩ :=
    channelIsoOfCopies (redPowerOldPaths χ (τ := τ) n hn)
  let i : π.obj ((E).functor.obj ((L).obj ⟨U⟩)) ≅ (E₀).functor.obj ((L₀).obj ⟨V⟩) :=
    π.mapIso big ≪≫ middle ≪≫ small.symm
  exact (E₀).inverse.mapIso i ≪≫ (E₀).unitIso.symm.app _

end TYSemigroups.AdjoinedUnit
