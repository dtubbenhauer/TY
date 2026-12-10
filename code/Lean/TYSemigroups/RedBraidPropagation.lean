import TYSemigroups.BlackStrandIdentity
import TYSemigroups.RedDiagramGeneration

/-! Moving a first-site Fourier clock to an adjacent pair by braiding.
The computation uses the placed diagrams, with their categorical negative
crossings. Every boundary has at least two red strands. -/

namespace TYSemigroups.Diagram.BlackStrand

open RedSites Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D

include H

omit [Fintype S] in
/-- A clock on the left translates each channel of its right-hand neighbour.
This identity already holds for TY data admitting no braiding. -/
theorem clock_projector_slide (d : ℕ) (i j : Fin (d+1)) (hij : i.val+1=j.val) (x a : A) :
    u D χ d i x * e D d j a = e D d j (a*x) * u D χ d i x := by
  rw [fourier_inversion D χ H d j a, fourier_inversion D χ H d j (a*x),
    mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_smul_comm, smul_mul_assoc, u_adjacent I χ H d i j hij, smul_smul,
    χ.value_mul_right, χ.value_symm x z, mul_inv_rev, mul_comm (χ.value z x)⁻¹]

omit [Fintype S] in
/-- The resulting conjugation shifts the root and leaves no scalar. -/
theorem clock_conjugate_projector (d : ℕ) (i j : Fin (d+1)) (hij : i.val+1=j.val) (x a : A) :
    u D χ d i x * e D d j a * u D χ d i x⁻¹ = e D d j (a*x) := by
  rw [clock_projector_slide I χ H d i j hij, mul_assoc, u_mul, mul_inv_cancel, u_one, mul_one]

omit [Fintype S] in
/-- Translating the neighbouring channels implements the same permutation as
splitting off an ambient label and reabsorbing it, for every choice of weights.
This comparison does not use a braiding. -/
theorem clock_conjugate_weighted_projectors (d : ℕ) (i j : Fin (d+1))
    (hij : i.val+1=j.val) (s : S) (f : A → k) :
    u D χ d i (I.retraction s) * place D d j (∑ a : A, f a • binary D a) * u D χ d i (I.retraction s)⁻¹ =
      place D d j (transport I χ τ s (∑ a : A, f a • binary D a)) := by
  classical
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (_ • ·)
  change u D χ d i (I.retraction s) * e D d j a * u D χ d i (I.retraction s)⁻¹ = _
  rw [clock_conjugate_projector I χ H d i j hij, transport_binary I χ τ]
  rfl

/-- For every two-red endomorphism, whiskering by any ambient black strand and
absorbing it into the pair is implemented by conjugation by the adjacent
clock. The ordered basis reduces the arbitrary coupon to the binary projectors. -/
theorem clock_conjugate_coupon (d : ℕ) (i j : Fin (d+1)) (hij : i.val+1=j.val)
    (s : S) (f : B D 0) :
    u D χ d i (I.retraction s) * place D d j f * u D χ d i (I.retraction s)⁻¹ =
      place D d j (transport I χ τ s f) := by
  classical
  let b := orderedBasis I χ H 0
  have bv (v : Fin 1 → A) : b v = u D χ 0 0 (v 0) := by
    simp [b, orderedBasis_apply, List.ofFn_succ]
  rw [← b.sum_repr f]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (_ • ·)
  rw [bv]
  exact clock_conjugate_weighted_projectors I χ H d i j hij s (χ.value (v 0))

/-- Conjugation by a clock on the preceding site agrees on the actual
crossing with splitting off its black label, crossing, and reabsorbing. -/
theorem clock_conjugate_crossing (c : (P).Braiding) (d : ℕ) (i j : Fin (d+1))
    (hij : i.val+1=j.val) (x : A) :
    u D χ d i x * place D d j (redCrossing I χ c) * u D χ d i x⁻¹ =
      place D d j (transport I χ τ (I.incl x) (redCrossing I χ c)) := by
  simpa only [I.retraction_incl] using
    clock_conjugate_coupon I χ H d i j hij (I.incl x) (redCrossing I χ c)

/-- From the clock on the left and the two signs of the next crossing,
produce the clock on the right. The scalar uses the given categorical braiding. -/
theorem adjacent_clock_from_crossings (c : (P).Braiding) (d : ℕ) (i j : Fin (d+1))
    (hij : i.val+1=j.val) (x : A) :
    ((parametersOfDiagram I χ H c).q x : k) •
        (u D χ d i x * place D d j (redCrossing I χ c) * u D χ d i x⁻¹ *
          place D d j (inverseCrossingAt I χ c none none)) =
      u D χ d j x := by
  rw [clock_conjugate_crossing I χ H c d i j hij, ← map_mul, ← map_smul]
  simpa only [placedSpectator, spectator, I.retraction_incl] using
    placedSpectator_eq_clock I χ H c (I.incl x) d j

/-- Inside any subalgebra containing the braid operators in both directions,
a first-site clock can be moved to any site. -/
theorem clock_mem_from_first (c : (P).Braiding) (d : ℕ) (C : Subalgebra k (B D d))
    (hc : ∀ j, place D d j (redCrossing I χ c) ∈ C)
    (hc' : ∀ j, place D d j (inverseCrossingAt I χ c none none) ∈ C)
    (x : A) (hx : u D χ d 0 x ∈ C) (j : Fin (d+1)) :
    u D χ d j x ∈ C := by
  have hi : x⁻¹ = x := inv_eq_of_mul_eq_one_right (exponent_two_of_braiding I χ H c x)
  induction j using Fin.induction with
  | zero => exact hx
  | succ j h =>
    rw [← adjacent_clock_from_crossings I χ H c d j.castSucc j.succ rfl x, hi]
    exact C.smul_mem (C.mul_mem (C.mul_mem (C.mul_mem h (hc j.succ)) h) (hc' j.succ)) _

/-- The algebra generated by positive and negative red crossings at every site
and normalized spectator insertions only at the first pair. -/
noncomputable def firstSiteBraidAlgebra (c : (P).Braiding) (X : Set S) (d : ℕ) :
    Subalgebra k (B D d) :=
  Algebra.adjoin k (
    (Set.range fun j => place D d j (redCrossing I χ c)) ∪
    (Set.range fun j => place D d j (inverseCrossingAt I χ c none none)) ∪
    ((fun s => placedSpectator I χ H c s d 0) '' X))

/-- Every label in the subgroup supplied by first-site spectators and the
crossing square gives a first-site clock in the generated algebra. -/
theorem firstSite_clock_mem_of_label_mem (c : (P).Braiding) (X : Set S)
    (a : A) (ha : ∀ z, χ.value a z = χ.value z z) (d : ℕ) (x : A)
    (hx : x ∈ Subgroup.closure (insert a (I.retraction '' X))) :
    u D χ d 0 x ∈ firstSiteBraidAlgebra I χ H c X d := by
  classical
  let C := firstSiteBraidAlgebra I χ H c X d
  have hp (j : Fin (d+1)) : place D d j (redCrossing I χ c) ∈ C :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨j,rfl⟩))
  let K : Subgroup A :=
    { carrier := {x | u D χ d 0 x ∈ C}
      one_mem' := by
        change u D χ d 0 1 ∈ C
        rw [u_one]
        exact C.one_mem
      mul_mem' := fun {x y} hx hy => by
        change u D χ d 0 (x*y) ∈ C
        rw [← u_mul]
        exact C.mul_mem hx hy
      inv_mem' := fun {x} hx => by
        change u D χ d 0 x⁻¹ ∈ C
        rwa [inv_eq_of_mul_eq_one_right (exponent_two_of_braiding I χ H c x)] }
  have hle : Subgroup.closure (insert a (I.retraction '' X)) ≤ K := by
    apply (Subgroup.closure_le K).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hxa | ⟨s,hs,rfl⟩
    · subst x
      change u D χ d 0 a ∈ C
      have hm := C.pow_mem (hp 0) 2
      rw [placedRedCrossing_sq_eq_clock I χ H c d 0 a ha] at hm
      let b : k := (parametersOfDiagram I χ H c).β
      have hb : b ≠ 0 := (parametersOfDiagram I χ H c).β.ne_zero
      change b^2 • u D χ d 0 a ∈ C at hm
      have undo := C.smul_mem hm ((b^2)⁻¹)
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hb), one_smul] at undo
      exact undo
    · change u D χ d 0 (I.retraction s) ∈ C
      rw [← placedSpectator_eq_clock I χ H c]
      exact Algebra.subset_adjoin (Or.inr ⟨s,hs,rfl⟩)
  exact hle hx

/-- The square of a crossing supplies the characteristic clock. It is enough
for the retractions of available first-site labels and this label together
to generate the ideal group. -/
theorem firstSiteBraidAlgebra_eq_top_of_characteristic (c : (P).Braiding) (X : Set S)
    (a : A) (ha : ∀ z, χ.value a z = χ.value z z)
    (hspan : Subgroup.closure (insert a (I.retraction '' X)) = ⊤) (d : ℕ) :
    firstSiteBraidAlgebra I χ H c X d = ⊤ := by
  classical
  let C := firstSiteBraidAlgebra I χ H c X d
  have hp (j : Fin (d+1)) : place D d j (redCrossing I χ c) ∈ C :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨j,rfl⟩))
  have hn (j : Fin (d+1)) : place D d j (inverseCrossingAt I χ c none none) ∈ C :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨j,rfl⟩))
  apply top_unique
  rw [← diagram_generates I χ H d]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨j,x⟩,rfl⟩
  apply clock_mem_from_first I χ H c d C hp hn x _ j
  apply firstSite_clock_mem_of_label_mem I χ H c X a ha d x
  rw [hspan]
  trivial

/-- A generating set of retracted black labels at the first pair suffices,
uniformly in the positive red power. -/
theorem firstSiteBraidAlgebra_eq_top_of_generating (c : (P).Braiding) (X : Set S)
    (hX : Subgroup.closure (I.retraction '' X) = ⊤) (d : ℕ) :
    firstSiteBraidAlgebra I χ H c X d = ⊤ := by
  obtain ⟨a, ha, _⟩ := exists_characteristic_clock I χ H c
  apply firstSiteBraidAlgebra_eq_top_of_characteristic I χ H c X a ha _ d
  apply top_unique
  rw [← hX]
  exact Subgroup.closure_mono (Set.subset_insert ..)

/-- With all ambient black labels available, a first-pair insertion and the
red braid operators generate the entire diagram endomorphism algebra. -/
theorem firstSiteBraidAlgebra_univ (c : (P).Braiding) (d : ℕ) :
    firstSiteBraidAlgebra I χ H c Set.univ d = ⊤ := by
  apply firstSiteBraidAlgebra_eq_top_of_generating
  apply top_unique
  intro x _
  exact Subgroup.subset_closure ⟨I.incl x,Set.mem_univ _,I.retraction_incl x⟩

/-- The inverse of a positive red crossing is a scaled cube, with the
coefficient read from the same categorical braiding. -/
theorem placedNegative_eq_scaled_cube (c : (P).Braiding) (d : ℕ) (i : Fin (d+1)) :
    place D d i (inverseCrossingAt I χ c none none) =
      (((parametersOfDiagram I χ H c).β : k)^4)⁻¹ •
        (place D d i (redCrossing I χ c))^3 := by
  let b : k := (parametersOfDiagram I χ H c).β
  let f := place D d i (redCrossing I χ c)
  let g := place D d i (inverseCrossingAt I χ c none none)
  have hb : b ≠ 0 := (parametersOfDiagram I χ H c).β.ne_zero
  have hfg : f * g = 1 := by
    let F := place D d i
    let v := redCrossingUnit I χ c
    change F v.val * F v.inv = 1
    rw [← map_mul, v.val_inv, map_one]
  obtain ⟨a, _, hs⟩ := exists_characteristic_clock I χ H c
  have hsq : f^2 = b^2 • u D χ d i a := hs d i
  have hfour : f^4 = b^4 • (1 : B D d) := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add f, hsq, smul_mul_smul_comm, u_mul,
      exponent_two_of_braiding I χ H c, u_one, pow_add b]
  change g = (b^4)⁻¹ • f^3
  calc
    _ = (b^4)⁻¹ • ((b^4 • (1 : B D d)) * g) := by
      rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 4 hb), one_smul]
    _ = (b^4)⁻¹ • (f^4 * g) := by rw [hfour]
    _ = _ := by rw [show f^4 = f^3 * f from pow_succ f 3, mul_assoc, hfg, mul_one]

/-- The same operations with only the positive red crossings supplied. -/
noncomputable def firstSitePositiveAlgebra (c : (P).Braiding) (X : Set S) (d : ℕ) :
    Subalgebra k (B D d) :=
  Algebra.adjoin k (
    (Set.range fun j => place D d j (redCrossing I χ c)) ∪
    ((fun s => placedSpectator I χ H c s d 0) '' X))

/-- Negative red crossings need not be given as separate generators. -/
theorem firstSitePositiveAlgebra_eq (c : (P).Braiding) (X : Set S) (d : ℕ) :
    firstSitePositiveAlgebra I χ H c X d = firstSiteBraidAlgebra I χ H c X d := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ (h | h)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl h))
    · exact Algebra.subset_adjoin (Or.inr h)
  · apply Algebra.adjoin_le
    rintro _ ((h | ⟨i,rfl⟩) | h)
    · exact Algebra.subset_adjoin (Or.inl h)
    · change place D d i (inverseCrossingAt I χ c none none) ∈ firstSitePositiveAlgebra I χ H c X d
      rw [placedNegative_eq_scaled_cube I χ H c]
      let C := firstSitePositiveAlgebra I χ H c X d
      have hi : place D d i (redCrossing I χ c) ∈ C := Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)
      exact C.smul_mem (C.pow_mem hi 3) _
    · exact Algebra.subset_adjoin (Or.inr h)

end TYSemigroups.Diagram.BlackStrand
