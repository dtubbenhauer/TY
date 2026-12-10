import TYSemigroups.BlackPowerUnits
import TYSemigroups.ColumnIntertwiner

/-! # The simple modules of a black tensor power (Proposition 2E.6)
The construction applies to every finite sum of graded lines, including
positive powers in the absence of a global unit. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Powers
noncomputable section
open scoped Classical
variable {S k : Type*} [Field k] (M : Space S k)
abbrev Column (t : S) := strand t ⟶ M

def columnCoordinates (t : S) : Column M t ≃ₗ[k] (Fiber M t → k) where
  toFun f i := (f PUnit.unit i.val).val
  invFun x _ j := if h : (M.X j).degree = t then ⟨x ⟨j,h⟩,fun h' => (h' h.symm).elim⟩ else 0
  left_inv f := by
    apply Mat_.hom_ext; rintro ⟨⟩ j; apply Subtype.ext
    by_cases h : (M.X j).degree=t
    · simp only [dif_pos h]
    · simp only [dif_neg h]; exact ((f PUnit.unit j).property (Ne.symm h)).symm
  right_inv v := by funext i; simp only [dif_pos i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- This basis consists of the actual summand inclusions. -/
def columnBasis (t : S) : Basis (Fiber M t) k (Column M t) :=
  (Pi.basisFun k _).map (columnCoordinates M t).symm

theorem columnBasis_apply {t : S} (v : Fiber M t) : columnBasis M t v = inclusion M v := by
  apply (columnCoordinates M t).injective
  rw [columnBasis,Basis.map_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
  funext i
  change ((Pi.single v (1:k) : Fiber M t → k) i) = if v.val=i.val then 1 else 0
  simp [Pi.single_apply,Subtype.ext_iff,eq_comm]

theorem columnCoordinates_smul (t : S) (f : End M) (v : Column M t) :
    columnCoordinates M t (f • v) = (blocks M f t).mulVec (columnCoordinates M t v) := by
  funext i
  let ev : ((⟨t⟩ : Line S k) ⟶ M.X i.val) →ₗ[k] k :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change ev ((v ≫ f) PUnit.unit i.val) = _
  rw [Mat_.comp_apply,map_sum]
  let W := fun x : M.ι => (v PUnit.unit x).val * (f x i.val).val
  change ∑ x, W x = _
  have split := Fintype.sum_subtype_add_sum_subtype (fun x : M.ι => (M.X x).degree=t) W
  have zero : (∑ x : {j : M.ι // (M.X j).degree ≠ t}, W x.val) = 0 := by
    apply Finset.sum_eq_zero; intro x _; simp [W,(v PUnit.unit x.val).property (Ne.symm x.property)]
  rw [zero,add_zero] at split
  rw [← split]
  apply Finset.sum_congr rfl; intro x _; exact mul_comm ..

abbrev Root := {s : S // Nonempty (Fiber M s)}

/-- A nonzero column vector generates every other column vector under the
postcomposition action of the actual endomorphism algebra. -/
theorem column_simple (t : Root M) : IsSimpleModule (End M) (Column M t.val) := by
  let κ := columnCoordinates M t.val
  letI : Nonempty (Fiber M t.val) := t.property
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨κ.symm.injective.nontrivial,?_⟩
  intro v hv w
  obtain ⟨m,hm⟩ := Diagram.RedCells.exists_mulVec_eq (κ v) (κ w) (fun h => hv (κ.map_eq_zero_iff.mp h))
  let f := (blocks M).symm (Pi.single t.val m)
  refine ⟨f,κ.injective ?_⟩
  change κ (f • v) = κ w
  rw [columnCoordinates_smul]
  simpa [f] using hm

theorem column_equiv_iff (t s : Root M) :
    Nonempty (Column M t.val ≃ₗ[End M] Column M s.val) ↔ t=s := by
  constructor
  · rintro ⟨e⟩
    by_contra h
    have st : s.val ≠ t.val := fun eq => h (Subtype.ext eq.symm)
    let z := (blocks M).symm (Pi.single t.val 1)
    letI := column_simple M t
    letI := IsSimpleModule.nontrivial (End M) (Column M t.val)
    obtain ⟨v,hv⟩ := exists_ne (0 : Column M t.val)
    have on : z • v = v := by
      apply (columnCoordinates M t.val).injective
      rw [columnCoordinates_smul]; simp [z]
    have off : z • e v = 0 := by
      apply (columnCoordinates M s.val).injective
      rw [columnCoordinates_smul,map_zero]; simp [z,Pi.single_eq_of_ne st]
    exact hv (e.map_eq_zero_iff.mp (by rw [← on,e.map_smul]; exact off))
  · rintro rfl; exact ⟨LinearEquiv.refl _ _⟩

variable [Fintype S]
theorem complete : ∑ t : S, ∑ i : Fiber M t, treePair M i i = 1 := by
  apply (blocks M).injective
  simp only [map_sum,map_one,treePair_single]
  funext s
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single s]
  · simp only [Pi.single_eq_same]
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single i]
    · simp [Matrix.stdBasisMatrix,Matrix.one_apply]
    · intro a _ h; simp [Matrix.stdBasisMatrix,h]
    · simp
  · intro t _ h; simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

/-- Every arbitrary simple left module, in any universe, is isomorphic to
the splitting Hom at exactly one occurring root. -/
theorem existsUnique_column (V : Type*) [AddCommGroup V] [Module (End M) V] [IsSimpleModule (End M) V] :
    ∃! t : Root M, Nonempty (Column M t.val ≃ₗ[End M] V) := by
  obtain ⟨t,ht,⟨f⟩⟩ := Diagram.RedCells.exists_simple_column (X:=M) strand (Fiber M)
    (fun _ a => projection M a) (fun _ a => inclusion M a) (complete M)
    (fun t ht => column_simple M ⟨t,ht⟩) V
  exact ⟨⟨t,ht⟩,⟨f⟩,fun s ⟨g⟩ => (column_equiv_iff M s ⟨t,ht⟩).mp ⟨g.trans f.symm⟩⟩

variable [Semigroup S] (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

/-- In the (n+1)-st power the postcomposition column has dimension d_{n+1}(t). -/
theorem powerColumn_finrank (n : ℕ) (t : S) :
    Module.finrank k (Column (power ω hω n) t) = count n t := by
  rw [(columnCoordinates _ _).finrank_eq,Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_congr (degreeTupleEquiv ω hω n t)

end
end TYSemigroups.BlackGraded.Powers
