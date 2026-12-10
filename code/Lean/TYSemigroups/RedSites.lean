import TYSemigroups.RedPlacement
import Mathlib.Algebra.Module.BigOperators

/-! The Fourier operators (6B.1), their inverse transform, and their
single-site products, all in the presented diagram endomorphism algebra. -/

open CategoryTheory
namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k) (χ : TYBicharacter A k)

/-- Binary projector regarded as an element of the endomorphism algebra. -/
noncomputable def binary (b : A) : B R 0 := ThreeRedTrees.binaryProjector R b

/-- Project the adjacent pair at paper site `i.val+1` through black channel `b`. -/
noncomputable def e (d : ℕ) (i : Fin (d+1)) (b : A) : B R d :=
  place R d i (binary R b)

/-- The Fourier transform of the adjacent-pair channel projectors. -/
noncomputable def u (d : ℕ) (i : Fin (d+1)) (x : A) : B R d :=
  ∑ b : A, χ.value x b • e R d i b

@[simp] theorem e_castSucc (d : ℕ) (i : Fin (d+1)) (b : A) :
    e R (d+1) i.castSucc b = extend R d (e R d i b) := by simp [e]

@[simp] theorem e_last (d : ℕ) (b : A) :
    e R (d+1) (Fin.last (d+1)) b = atEnd R d (ThreeRedTrees.binaryProjector R b) := by simp [e, binary]

theorem u_place (d : ℕ) (i : Fin (d+1)) (x : A) :
    u R χ d i x = place R d i (u R χ 0 0 x) := by simp [u, e]

@[simp] theorem u_castSucc (d : ℕ) (i : Fin (d+1)) (x : A) :
    u R χ (d+1) i.castSucc x = extend R d (u R χ d i x) := by simp [u]

@[simp] theorem u_last (d : ℕ) (x : A) :
    u R χ (d+1) (Fin.last (d+1)) x = atEnd R d (u R χ 0 0 x) := by
  rw [u_place, place_last]

theorem e_complete (d : ℕ) (i : Fin (d+1)) : ∑ b, e R d i b = 1 := by
  unfold e
  rw [← map_sum (place R d i)]
  exact (congrArg (place R d i) (ThreeRedTrees.binary_complete R)).trans (map_one _)

private noncomputable abbrev channel (b : A) := ThreeRedTrees.redChannels (I := I) b
private noncomputable abbrev proj (b : A) := ofRaw R (Raw.proj none none (channel (I := I) b))
private noncomputable abbrev incl (b : A) := ofRaw R (Raw.incl none none (channel (I := I) b))

open scoped Classical in
theorem binary_mul (a b : A) :
    binary R a * binary R b =
      if a = b then binary R a else 0 := by
  change compQ R (compQ R (proj R b) (incl R b)) (compQ R (proj R a) (incl R a)) = _
  rw [compQ_assoc, ← compQ_assoc R (incl R b) (proj R a)]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl, vertex_cancel, compQ_id_left]
    rfl
  · rw [if_neg h, vertex_orthogonal R _ _ _ _ (fun hab => h ((ThreeRedTrees.redChannels.injective hab).symm))]
    simp

open scoped Classical in
theorem e_mul (d : ℕ) (i : Fin (d+1)) (a b : A) :
    e R d i a * e R d i b = if a = b then e R d i a else 0 := by
  unfold e
  rw [← map_mul, binary_mul]
  split_ifs <;> simp

@[simp] theorem u_one (d : ℕ) (i : Fin (d+1)) : u R χ d i 1 = 1 := by simp [u, e_complete]

theorem u_mul (d : ℕ) (i : Fin (d+1)) (x y : A) :
    u R χ d i x * u R χ d i y = u R χ d i (x*y) := by
  classical
  simp only [u, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, e_mul, smul_ite, smul_zero,
    χ.value_mul_left]
  simp

open scoped Classical in
/-- Character orthogonality for a column paired with the inverse column. -/
theorem fourier_column_sum (a b : A) :
    ∑ x, (χ.value x b)⁻¹ * χ.value x a = if a = b then (Fintype.card A : k) else 0 := by
  rw [← χ.orthogonality a b]
  apply Finset.sum_congr rfl
  intro x _
  rw [χ.value_mul_left, χ.value_inv_left, χ.value_symm x a, χ.value_symm x b, mul_comm]

/-- Lemma 6B.2. The inverse Fourier sum in the actual diagram algebra. -/
theorem fourier_inversion {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)
    (d : ℕ) (i : Fin (d+1)) (b : A) :
    e R d i b = (Fintype.card A : k)⁻¹ • ∑ x : A, (χ.value x b)⁻¹ • u R χ d i x := by
  classical
  have hn : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at hτ
  conv_rhs => enter [2]; simp only [u, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, fourier_column_sum]
  simp [ite_smul, smul_smul, hn]

end TYSemigroups.Diagram.RedSites
