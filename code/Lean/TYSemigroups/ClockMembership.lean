import TYSemigroups.FirstSiteCriterion

/-! Which *individual* ordered Fourier basis vectors can be formed from the
red crossings and the permitted black strands on the first pair? -/

namespace TYSemigroups.Diagram.BlackStrand

open RedSites Braiding

private theorem one_site_prod {G M : Type*} [One G] [Monoid M]
    (n : ℕ) (u : Fin n → G → M) (hu : ∀ i, u i 1 = 1) (i : Fin n) (x : G) :
    (List.ofFn fun j => u j (if j = i then x else 1)).prod = u i x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp [List.ofFn_succ, hu, List.ofFn_const]
    | succ i =>
      rw [List.ofFn_succ, List.prod_cons]
      simp only [(Fin.succ_ne_zero i).symm, Fin.succ_inj, if_false, hu, one_mul]
      exact ih (fun j => u j.succ) (fun j => hu j.succ) i

private theorem prod_smul_ofFn {k M : Type*} [Field k] [Ring M] [Algebra k M]
    (n : ℕ) (v : Fin n → M) (w : Fin n → k) :
    (List.ofFn fun i => w i • v i).prod = (List.ofFn w).prod • (List.ofFn v).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ]
    simp only [List.prod_cons]
    rw [ih (fun i => v i.succ) (fun i => w i.succ), smul_mul_smul_comm]


private theorem basis_index_of_smul {ι k M : Type*} [Field k] [AddCommGroup M]
    [Module k M] (b : Basis ι k M) {i j : ι} {r : k} (h : r • b i = b j) : i = j := by
  classical
  by_contra hne
  have z := congrArg (b.coord j) h
  simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hne, Ne.symm hne] at z

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ

/-- A compensated isometry sends a named basis vector to the indicated
multiple of the vector obtained by transforming every one of its labels. -/
theorem isometry_orderedBasis (p : χ.BraidingParameters τ) (F : A ≃* A)
    (hF : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (v : Fin (d+1) → A) :
    ClockSymmetry.action I χ H p F hF d (orderedBasis I χ H d v) =
      (List.ofFn fun i => (p.q (F (v i)) : k) / (p.q (v i) : k)).prod •
        orderedBasis I χ H d (fun i => F (v i)) := by
  simp only [orderedBasis_apply, map_list_prod, List.map_ofFn, Function.comp_def,
    ClockSymmetry.action_u]
  apply prod_smul_ofFn

/-- An ordered Fourier basis vector belongs to the accessible diagram
subalgebra exactly when every site has a label in the indicated subgroup.
This classifies individual vectors even when the subalgebra is proper. -/
theorem orderedBasis_mem_firstSiteBraidAlgebra_iff (c : (additiveSemigroupal D).Braiding)
    (X : Set S) (a : A) (ha : ∀ z, χ.value a z = χ.value z z)
    (d : ℕ) (v : Fin (d+1) → A) :
    orderedBasis I χ H d v ∈ firstSiteBraidAlgebra I χ H c X d ↔
      ∀ j, v j ∈ Subgroup.closure (insert a (I.retraction '' X)) := by
  classical
  let K := Subgroup.closure (insert a (I.retraction '' X))
  let C := firstSiteBraidAlgebra I χ H c X d
  constructor
  · intro hm j
    by_contra hx
    have haK : a ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
    obtain ⟨F,hF,hfix,hmove⟩ := χ.exists_isometry_moving H (exponent_two_of_braiding I χ H c)
      K a ha haK hx
    have le := firstSiteBraidAlgebra_le_equalizer I χ H c X F hF
      (fun s hs => hfix _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨s,hs,rfl⟩))) d
    have eq := le hm
    change ClockSymmetry.action I χ H (parametersOfDiagram I χ H c) F hF d
      (orderedBasis I χ H d v) = orderedBasis I χ H d v at eq
    rw [isometry_orderedBasis] at eq
    exact hmove (congrFun (basis_index_of_smul (orderedBasis I χ H d) eq) j)
  · intro hv
    have hp (j : Fin (d+1)) : place D d j (redCrossing I χ c) ∈ C :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨j,rfl⟩))
    have hn (j : Fin (d+1)) : place D d j (inverseCrossingAt I χ c none none) ∈ C :=
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨j,rfl⟩))
    rw [orderedBasis_apply]
    apply C.list_prod_mem
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    exact clock_mem_from_first I χ H c d C hp hn (v j)
      (firstSite_clock_mem_of_label_mem I χ H c X a ha d (v j) (hv j)) j

/-- At any specified pair, this decides membership of each individual
Fourier diagram from the first-site black labels. -/
theorem clock_mem_firstSiteBraidAlgebra_iff (c : (additiveSemigroupal D).Braiding)
    (X : Set S) (a : A) (ha : ∀ z, χ.value a z = χ.value z z)
    (d : ℕ) (i : Fin (d+1)) (x : A) :
    u D χ d i x ∈ firstSiteBraidAlgebra I χ H c X d ↔
      x ∈ Subgroup.closure (insert a (I.retraction '' X)) := by
  classical
  let v : Fin (d+1) → A := fun j => if j = i then x else 1
  have single : orderedBasis I χ H d v = u D χ d i x := by
    rw [orderedBasis_apply]
    exact one_site_prod (d+1) (u D χ d) (u_one D χ d) i x
  rw [← single, orderedBasis_mem_firstSiteBraidAlgebra_iff I χ H c X a ha d v]
  constructor
  · intro h
    simpa [v] using h i
  · intro hx j
    by_cases hj : j = i
    · simpa [v,hj] using hx
    · simpa only [v, if_neg hj] using (Subgroup.closure (insert a (I.retraction '' X))).one_mem

/-- Inclusion of two accessible diagram algebras is detected exactly by
inclusion of the subgroups of labels supplied by their first-pair insertions
and the characteristic clock. -/
theorem firstSiteBraidAlgebra_le_iff (c : (additiveSemigroupal D).Braiding)
    (X Y : Set S) (a : A) (ha : ∀ z, χ.value a z = χ.value z z) (d : ℕ) :
    firstSiteBraidAlgebra I χ H c X d ≤ firstSiteBraidAlgebra I χ H c Y d ↔
      Subgroup.closure (insert a (I.retraction '' X)) ≤
        Subgroup.closure (insert a (I.retraction '' Y)) := by
  constructor
  · intro h x hx
    exact (clock_mem_firstSiteBraidAlgebra_iff I χ H c Y a ha d 0 x).mp
      (h ((clock_mem_firstSiteBraidAlgebra_iff I χ H c X a ha d 0 x).mpr hx))
  · intro h
    apply Algebra.adjoin_le
    rintro z ((hz | hz) | ⟨s,hs,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hz))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hz))
    · change placedSpectator I χ H c s d 0 ∈ firstSiteBraidAlgebra I χ H c Y d
      rw [placedSpectator_eq_clock]
      apply (clock_mem_firstSiteBraidAlgebra_iff I χ H c Y a ha d 0 (I.retraction s)).mpr
      exact h (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨s,hs,rfl⟩))

/-- Two sets of first-site black labels generate the same diagram subalgebra
exactly when they give the same characteristic-augmented subgroup. -/
theorem firstSiteBraidAlgebra_eq_iff (c : (additiveSemigroupal D).Braiding)
    (X Y : Set S) (a : A) (ha : ∀ z, χ.value a z = χ.value z z) (d : ℕ) :
    firstSiteBraidAlgebra I χ H c X d = firstSiteBraidAlgebra I χ H c Y d ↔
      Subgroup.closure (insert a (I.retraction '' X)) =
        Subgroup.closure (insert a (I.retraction '' Y)) := by
  constructor
  · intro h
    exact le_antisymm ((firstSiteBraidAlgebra_le_iff I χ H c X Y a ha d).mp h.le)
      ((firstSiteBraidAlgebra_le_iff I χ H c Y X a ha d).mp h.ge)
  · intro h
    exact le_antisymm ((firstSiteBraidAlgebra_le_iff I χ H c X Y a ha d).mpr h.le)
      ((firstSiteBraidAlgebra_le_iff I χ H c Y X a ha d).mpr h.ge)

/-- Spectator labels whose ideal images belong to a prescribed subgroup.
The embedded ideal provides a lift of each element of the subgroup. -/
def labelsForSubgroup (K : Subgroup A) : Set S := {s | I.retraction s ∈ K}

omit [Fintype A] [Fintype S] in
/-- Recover a subgroup containing the characteristic label from the permitted
first-pair spectators selected by that subgroup. -/
theorem closure_labelsForSubgroup (a : A) (K : Subgroup A) (ha : a ∈ K) :
    Subgroup.closure (insert a (I.retraction '' labelsForSubgroup I K)) = K := by
  apply le_antisymm
  · apply (Subgroup.closure_le K).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨s,hs,rfl⟩
    · exact ha
    · exact hs
  · intro x hx
    apply Subgroup.subset_closure
    apply Set.mem_insert_of_mem
    refine ⟨I.incl x, ?_, I.retraction_incl x⟩
    change I.retraction (I.incl x) ∈ K
    rwa [I.retraction_incl]

/-- The entire poset of subalgebras obtained from available first-pair
spectators and red crossings is classified by the subgroups containing the
characteristic label. The map realizes a subgroup by allowing its preimage
under the ideal retraction. -/
noncomputable def firstSiteBraidAlgebraOrderIso (c : (additiveSemigroupal D).Braiding)
    (a : A) (ha : ∀ z, χ.value a z = χ.value z z) (d : ℕ) :
    {K : Subgroup A // a ∈ K} ≃o
      {C : Subalgebra k (B D d) // ∃ X : Set S, firstSiteBraidAlgebra I χ H c X d = C} := by
  let f (K : {K : Subgroup A // a ∈ K}) :
      {C : Subalgebra k (B D d) // ∃ X : Set S, firstSiteBraidAlgebra I χ H c X d = C} :=
    ⟨firstSiteBraidAlgebra I χ H c (labelsForSubgroup I K.1) d, _, rfl⟩
  have le (K L : {K : Subgroup A // a ∈ K}) : f K ≤ f L ↔ K ≤ L := by
    change firstSiteBraidAlgebra I χ H c (labelsForSubgroup I K.1) d ≤
      firstSiteBraidAlgebra I χ H c (labelsForSubgroup I L.1) d ↔ K.1 ≤ L.1
    rw [firstSiteBraidAlgebra_le_iff I χ H c _ _ a ha d, closure_labelsForSubgroup I a K.1 K.2,
      closure_labelsForSubgroup I a L.1 L.2]
  refine { toEquiv := Equiv.ofBijective f ⟨?_, ?_⟩, map_rel_iff' := le _ _ }
  · intro K L h
    exact le_antisymm ((le K L).mp h.le) ((le L K).mp h.ge)
  · rintro ⟨C,X,hC⟩
    let K := Subgroup.closure (insert a (I.retraction '' X))
    have haK : a ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
    refine ⟨⟨K,haK⟩, Subtype.ext ?_⟩
    change firstSiteBraidAlgebra I χ H c (labelsForSubgroup I K) d = C
    rw [← hC, firstSiteBraidAlgebra_eq_iff I χ H c _ _ a ha d, closure_labelsForSubgroup I a K haK]

@[simp] theorem firstSiteBraidAlgebraOrderIso_apply (c : (additiveSemigroupal D).Braiding)
    (a : A) (ha : ∀ z, χ.value a z = χ.value z z) (d : ℕ) (K : {K : Subgroup A // a ∈ K}) :
    (firstSiteBraidAlgebraOrderIso I χ H c a ha d K).1 =
      firstSiteBraidAlgebra I χ H c (labelsForSubgroup I K.1) d := rfl

private def changePredicate {α : Type*} [Preorder α] {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : Subtype p ≃o Subtype q where
  toFun x := ⟨x.1,(h x.1).mp x.2⟩
  invFun y := ⟨y.1,(h y.1).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem attainable_positive (c : (additiveSemigroupal D).Braiding) (d : ℕ)
    (C : Subalgebra k (B D d)) :
    (∃ X : Set S, firstSiteBraidAlgebra I χ H c X d = C) ↔
      (∃ X : Set S, firstSitePositiveAlgebra I χ H c X d = C) := by
  simp only [firstSitePositiveAlgebra_eq]

/-- The classification for an arbitrary boundary length at least two. The
generators in the codomain are the positive crossings of this boundary and
the first-pair spectator diagrams. The domain uses the characteristic label
obtained from the braiding itself. -/
noncomputable def powerBraidAlgebraOrderIso (c : (additiveSemigroupal D).Braiding)
    (n : ℕ) (hn : 2 ≤ n) :
    {K : Subgroup A // characteristicLabel I χ H c ∈ K} ≃o
      {C : Subalgebra k (CategoryTheory.End (Object.mk (R := D) (Word.redPower n (by omega)))) //
        ∃ X : Set S, Algebra.adjoin k (Set.range (positiveCrossingOnPower I χ c n hn) ∪
          firstSpectatorOnPower I χ H c n hn '' X) = C} :=
  match n, hn with
  | d+2, _ =>
    (firstSiteBraidAlgebraOrderIso I χ H c _ (characteristicLabel_spec I χ H c) d).trans
      (changePredicate (attainable_positive I χ H c d))

/-- The forward image generates exactly the prescribed diagrams using the
preimage of the input subgroup under the semigroup retraction. -/
theorem powerBraidAlgebraOrderIso_apply (c : (additiveSemigroupal D).Braiding)
    (n : ℕ) (hn : 2 ≤ n) (K : {K : Subgroup A // characteristicLabel I χ H c ∈ K}) :
    (powerBraidAlgebraOrderIso I χ H c n hn K).1 =
      Algebra.adjoin k (Set.range (positiveCrossingOnPower I χ c n hn) ∪
        firstSpectatorOnPower I χ H c n hn '' labelsForSubgroup I K.1) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  exact (firstSitePositiveAlgebra_eq I χ H c (labelsForSubgroup I K.1) d).symm

end TYSemigroups.Diagram.BlackStrand
