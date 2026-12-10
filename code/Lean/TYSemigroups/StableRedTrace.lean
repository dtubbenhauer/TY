import TYSemigroups.OrderedFourierClosure

/-! A cyclic functional on the red tower, invariant under appending an
identity strand, must satisfy the last-projector trace rule. Applying (6C.3)
one strand further to the right detects any nontrivial last Fourier label. -/

open CategoryTheory
namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
variable (L : ∀ d, B (globalRelations I χ τ) d →ₗ[k] k)
    (cyc : ∀ d (f g : B (globalRelations I χ τ) d), L d (f*g) = L d (g*f))
    (extTrace : ∀ d (f : B (globalRelations I χ τ) d), L (d+1) (extend (globalRelations I χ τ) d f) = L d f)

/-- A cyclic functional fixes the value under conjugation by a invertible
coupon. Thus a nontrivial commutation scalar against it forces vanishing. -/
private theorem vanish {B : Type*} [Ring B] [Algebra k B] (T : B →ₗ[k] k)
    (tr : ∀ f g, T (f*g) = T (g*f)) {x y z : B} {s : k}
    (hs : s ≠ 1) (hy : y*z = 1) (hz : z*y = 1) (hswap : x*y = s • (y*x)) : T x = 0 := by
  have hx : T x = s * T x := by
    calc
      _ = T ((x*y)*z) := by rw [mul_assoc, hy, mul_one]
      _ = s * T ((y*x)*z) := by rw [hswap, smul_mul_assoc, map_smul]; rfl
      _ = _ := by rw [mul_assoc, tr, mul_assoc, hz, mul_one]
  by_cases ht : T x = 0
  · exact ht
  · exact False.elim (hs (mul_right_cancel₀ ht (hx.symm.trans (one_mul _).symm)))

include hτ cyc extTrace
open scoped Classical

/-- Conjugate by the next-site generator on one more strand. -/
theorem fourierTrace_of_extension (d : ℕ) (f : B D d) (x : A) :
    L (d+1) (extend D d f * u D χ (d+1) (Fin.last (d+1)) x) =
      if x = 1 then L d f else 0 := by
  split_ifs with h
  · subst x; rw [u_one, mul_one, extTrace]
  obtain ⟨y,hy⟩ := χ.nondegenerate x h
  have hs : (χ.value x y)⁻¹ ≠ 1 := by simpa [TYBicharacter.value] using hy
  let F := extend D (d+1) (extend D d f)
  let i : Fin (d+3) := (Fin.last (d+1)).castSucc
  let j : Fin (d+3) := Fin.last (d+2)
  let U := u D χ (d+2) i x
  let V := u D χ (d+2) j y
  rw [← extTrace (d+1), map_mul, ← u_castSucc]
  change L (d+2) (F * U) = 0
  apply vanish _ (cyc (d+2)) (y := V) hs (z := u D χ (d+2) j y⁻¹)
  · dsimp only [V]
    rw [u_mul, mul_inv_cancel, u_one]
  · dsimp only [V]
    rw [u_mul, inv_mul_cancel, u_one]
  · have commute : F*V = V*F := by
      change F * u D χ (d+2) (Fin.last (d+2)) y = _
      dsimp only [V, j]
      rw [u_last]
      exact (extend_extend_commute D d f (u D χ 0 0 y)).eq
    have adj : U*V = (χ.value x y)⁻¹ • (V*U) :=
      u_adjacent I χ hτ (d+2) i j rfl x y
    rw [mul_assoc, adj, mul_smul_comm, ← mul_assoc, commute, mul_assoc]

/-- Fourier inversion gives the last-channel coefficient for any cyclic, stable family. -/
theorem markov_of_extension (d : ℕ) (f : B D d) (b : A) :
    L (d+1) (extend D d f * e D (d+1) (Fin.last (d+1)) b) =
      (Fintype.card A : k)⁻¹ * L d f := by
  classical
  rw [fourier_inversion D χ hτ]
  simp only [mul_smul_comm, Finset.mul_sum, map_sum, map_smul, smul_eq_mul,
    fourierTrace_of_extension I χ hτ L cyc extTrace, mul_ite, mul_zero]
  simp


private theorem binaryFourier_of_extension (x : A) :
    L 0 (u D χ 0 0 x) = if x = 1 then L 0 1 else 0 := by
  split_ifs with h
  · rw [h, u_one]
  obtain ⟨y, hy⟩ := χ.nondegenerate x h
  have hs : (χ.value x y)⁻¹ ≠ 1 := by simpa [TYBicharacter.value] using hy
  rw [← extTrace 0, ← u_castSucc]
  let i : Fin 2 := (0 : Fin 1).castSucc
  let j : Fin 2 := Fin.last 1
  apply vanish _ (cyc 1) (y := u D χ 1 j y) hs (z := u D χ 1 j y⁻¹)
  · rw [u_mul, mul_inv_cancel, u_one]
  · rw [u_mul, inv_mul_cancel, u_one]
  · exact u_adjacent I χ hτ 1 i j rfl x y

/-- The bottom channel computation uses the next site on three strands. -/
theorem binaryTrace_of_extension (b : A) :
    L 0 (binary D b) = (Fintype.card A : k)⁻¹ * L 0 1 := by
  change L 0 (e D 0 0 b) = _
  rw [fourier_inversion D χ hτ]
  simp only [map_sum, map_smul, smul_eq_mul, binaryFourier_of_extension I χ hτ L cyc extTrace,
    mul_ite, mul_zero]
  simp

/-- On the whole tower the normalization, cyclicity, and invariance under
appending one red identity determine the linear functional uniquely. -/
theorem stableTrace_eq_coord [Fintype S] (h : L 0 1 = 1) (d : ℕ) :
    L d = (orderedBasis I χ hτ d).coord (fun _ => 1) := by
  apply (orderedBasis I χ hτ d).ext
  intro v
  have word_eq : orderedBasis I χ hτ d v = powerOrderedWord D χ (d+2) (by omega) v := by
    rw [orderedBasis_apply]
    rfl
  conv_lhs => rw [word_eq]
  rw [orderedWord_of_last_site I χ hτ L (fun b => by
    simpa only [h, mul_one] using binaryTrace_of_extension I χ hτ L cyc extTrace b)
    (markov_of_extension I χ hτ L cyc extTrace), Fintype.prod_boole]
  by_cases hv : ∀ i, v i = 1
  · rw [if_pos hv]
    have eq : v = fun _ => 1 := funext hv
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq, if_pos rfl, if_true]
  · rw [if_neg hv]
    have ne : v ≠ fun _ => 1 := fun e => hv (fun i => congrFun e i)
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg ne, if_neg ne.symm]

end TYSemigroups.Diagram.RedSites
