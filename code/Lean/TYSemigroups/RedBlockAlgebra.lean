import TYSemigroups.EndBlockCoordinates
import TYSemigroups.RedPathCoordinates

/-! The odd and even red-power blocks (5E.2)/(6C.6), with the diagram matrix
units at the actual ambient roots and rows/columns in prefix order. -/

namespace TYSemigroups.Diagram.RedBlocks
open CategoryTheory RedPath
open scoped Classical

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
attribute [local instance] CombFamily.finiteIndex
abbrev Paths (A : Type*) (r : ℕ) := Fin r → A

private noncomputable def oddRestriction (r : ℕ) :
    ((s : Option S) → Matrix ((fixedComb D).Index (oddWord r) s) ((fixedComb D).Index (oddWord r) s) k)
      ≃ₐ[k] Matrix ((fixedComb D).Index (oddWord r) none) ((fixedComb D).Index (oddWord r) none) k := by
  classical
  apply AlgEquiv.ofBijective (Pi.evalAlgHom k _ none)
  constructor
  · intro f g h
    funext s
    by_cases hs : s = none
    · subst s
      exact h
    · letI := odd_other_empty D r s hs
      exact Subsingleton.elim _ _
  · intro m
    exact ⟨fun s => if h : none = s then h ▸ m else 0, by simp⟩

/-- Odd red powers have a single matrix algebra, in the paper's order of
prefix channels. -/
noncomputable def oddEquiv (r : ℕ) :
    End (Object.mk (R := D) (oddWord r)) ≃ₐ[k] Matrix (Paths A r) (Paths A r) k := by
  classical
  exact ((allBlocks I χ τ hτ _).trans (oddRestriction I χ τ r)).trans
    (Matrix.reindexAlgEquiv k k (oddIndexEquiv D r).symm)

/-- On even powers the last prefix is the fixed root in A, with all earlier
prefixes free. -/
noncomputable def evenEquiv (r : ℕ) :
    End (Object.mk (R := D) (evenWord r)) ≃ₐ[k] ((t : A) → Matrix (Paths A r) (Paths A r) k) := by
  classical
  let rj (t : A) := some (I.incl t)
  let rest := restrictProduct (R := k)
    (fun s => Matrix ((fixedComb D).Index (evenWord r) s) ((fixedComb D).Index (evenWord r) s) k)
    rj ((Option.some_injective S).comp I.incl_injective) (fun s hs => by
      letI := even_other_empty D r s hs
      infer_instance)
  exact ((allBlocks I χ τ hτ _).trans rest).trans
    (AlgEquiv.piCongrRight fun t => Matrix.reindexAlgEquiv k k (evenIndexEquiv D r t).symm)

/-- Enumerating all freely chosen prefixes gives matrix size (|A|^r). -/
private noncomputable def enumeratePaths (r : ℕ) : Paths A r ≃ Fin (Fintype.card A ^ r) :=
  Fintype.equivFinOfCardEq (by simp [Paths])

/-- The usual numbered matrix algebra of size (|A|^r) in (6C.6), odd case. -/
noncomputable def oddCardEquiv (r : ℕ) :
    End (Object.mk (R := D) (oddWord r)) ≃ₐ[k]
      Matrix (Fin (Fintype.card A ^ r)) (Fin (Fintype.card A ^ r)) k :=
  (oddEquiv I χ τ hτ r).trans (Matrix.reindexAlgEquiv k k (enumeratePaths r))

/-- The product of |A| numbered matrix algebras of size (|A|^r), even case. -/
noncomputable def evenCardEquiv (r : ℕ) :
    End (Object.mk (R := D) (evenWord r)) ≃ₐ[k]
      (A → Matrix (Fin (Fintype.card A ^ r)) (Fin (Fintype.card A ^ r)) k) :=
  (evenEquiv I χ τ hτ r).trans (AlgEquiv.piCongrRight fun _ =>
    Matrix.reindexAlgEquiv k k (enumeratePaths r))

theorem oddEquiv_entry (r : ℕ) (f : End (Object.mk (R := D) (oddWord r))) (b a : Paths A r) :
    oddEquiv I χ τ hτ r f b a = fixedCoefficients I χ τ hτ _ _ f
      ⟨none,oddIndexEquiv D r a, oddIndexEquiv D r b⟩ := by
  exact allBlocks_entry I χ τ hτ _ _ _ _ _

theorem evenEquiv_entry (r : ℕ) (f : End (Object.mk (R := D) (evenWord r)))
    (t : A) (b a : Paths A r) :
    evenEquiv I χ τ hτ r f t b a = fixedCoefficients I χ τ hτ _ _ f
      ⟨some (I.incl t),evenIndexEquiv D r t a, evenIndexEquiv D r t b⟩ := by
  exact allBlocks_entry I χ τ hτ _ _ _ _ _

/-- A scalar multiple of a splitting tree gives the corresponding odd matrix column. -/
theorem oddEquiv_action_entry (r : ℕ) (f : End (Object.mk (R := D) (oddWord r)))
    (a b i : Paths A r) (c : k)
    (h : compQ D ((fixedComb D).J (oddIndexEquiv D r a)) f =
      c • (fixedComb D).J (oddIndexEquiv D r b)) :
    oddEquiv I χ τ hτ r f i a = if i = b then c else 0 := by
  rw [oddEquiv_entry, coefficient_of_action I χ τ hτ _ _ _ _ _ _ _ h]
  simp

/-- A scalar multiple of a splitting tree gives the corresponding column in the even root block. -/
theorem evenEquiv_action_entry (r : ℕ) (f : End (Object.mk (R := D) (evenWord r)))
    (t : A) (a b i : Paths A r) (c : k)
    (h : compQ D ((fixedComb D).J (evenIndexEquiv D r t a)) f =
      c • (fixedComb D).J (evenIndexEquiv D r t b)) :
    evenEquiv I χ τ hτ r f t i a = if i = b then c else 0 := by
  rw [evenEquiv_entry, coefficient_of_action I χ τ hτ _ _ _ _ _ _ _ h]
  simp

/-- The splitting-tree pair in the odd red power is the elementary matrix
whose row is the target and whose column is the source. -/
theorem oddEquiv_matrixUnit (r : ℕ) (a b : Paths A r) :
    oddEquiv I χ τ hτ r (fixedPairMap I χ τ _ _
      ⟨none, oddIndexEquiv D r a, oddIndexEquiv D r b⟩) = Matrix.stdBasisMatrix b a 1 := by
  classical
  ext i j
  rw [oddEquiv_entry, TreeBasis.matrixUnitImages_iff.mp (fixedPairImages I χ τ hτ _ _)]
  by_cases hi : i = b <;> by_cases hj : j = a <;>
    simp [Matrix.stdBasisMatrix, hi, hj, Ne.symm, and_comm]

/-- Even matrix units act on the block of their common ambient root alone. -/
theorem evenEquiv_matrixUnit (r : ℕ) (t : A) (a b : Paths A r) :
    evenEquiv I χ τ hτ r (fixedPairMap I χ τ _ _
      ⟨some (I.incl t), evenIndexEquiv D r t a, evenIndexEquiv D r t b⟩) =
      Pi.single t (Matrix.stdBasisMatrix b a 1) := by
  classical
  funext u
  by_cases hu : u = t
  · subst u
    rw [Pi.single_eq_same]
    ext i j
    rw [evenEquiv_entry, TreeBasis.matrixUnitImages_iff.mp (fixedPairImages I χ τ hτ _ _)]
    by_cases hi : i = b <;> by_cases hj : j = a <;>
      simp [Matrix.stdBasisMatrix, hi, hj, Ne.symm, and_comm]
  · rw [Pi.single_eq_of_ne hu]
    ext i j
    rw [evenEquiv_entry, TreeBasis.matrixUnitImages_iff.mp (fixedPairImages I χ τ hτ _ _)]
    have h : some (I.incl u) ≠ some (I.incl t) := fun e => hu (I.incl_injective (Option.some.inj e))
    exact if_neg (fun e => h (congrArg Sigma.fst e))

end TYSemigroups.Diagram.RedBlocks
