import TYSemigroups.RedPathFormulas
import TYSemigroups.RedCrossingSquare

/-! The path action following Proposition 8C.1, in the fixed splitting comb
of each positive red power. Site indices in Lean start at zero. -/
namespace TYSemigroups.Diagram.RedPath
open RedSites RedClock Braiding
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2=1)
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "D" => globalRelations I χ τ
local notation "p" => parametersOfDiagram I χ H c
local notation "Jₑ" => (fun r t a => CombFamily.J (fixedComb D) (evenIndexEquiv D r t a))
local notation "Jₒ" => (fun r a => CombFamily.J (fixedComb D) (oddIndexEquiv D r a))

private theorem spectral_sum (b : A) :
    (τ / ((p).β : k)) * (∑ x, ((p).q x : k) * χ.value x b) = ((p).β : k) / ((p).q b : k) := by
  have h := (p).toRefinement.gauss_shift b
  simp_rw [χ.value_symm b] at h
  rw [h]
  field_simp
  linear_combination -((p).q b : k) * (p).beta_sq

/-- The actual crossing as a Fourier sum of the placed clocks. -/
theorem crossing_eq_sum_clocks (d : ℕ) (i : Fin (d+1)) :
    place D d i (redCrossing I χ c) =
      (τ / ((p).β : k)) • ∑ x, ((p).q x : k) • u D χ d i x := by
  rw [redCrossing_eq_sum I χ H c, map_sum]
  simp only [map_smul]
  change (∑ b : A, (((p).β : k) / ((p).q b : k)) • e D d i b) = _
  conv_lhs => enter [2,b]; rw [← spectral_sum I χ H c b]
  simp only [u, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul, mul_assoc]
  rw [Finset.sum_comm]

private theorem crossing_clock {W : Word S} {d : ℕ} (v : Hom D W (word d))
    (i : Fin (d+1)) (b : A) (h : ∀ x : A, compQ D v (u D χ d i x) = χ.value x b • v) :
    compQ D v (place D d i (redCrossing I χ c)) = (((p).β : k) / ((p).q b : k)) • v := by
  rw [crossing_eq_sum_clocks I χ H c]
  simp only [map_smul, map_sum, h, smul_smul, ← Finset.sum_smul, spectral_sum I χ H c]

private theorem crossing_shift {W : Word S} {d : ℕ} (v : Hom D W (word d))
    (i : Fin (d+1)) (a : A) (v' : A → Hom D W (word d))
    (h : ∀ x : A, compQ D v (u D χ d i x) = v' (x⁻¹*a)) :
    compQ D v (place D d i (redCrossing I χ c)) =
      (τ / ((p).β : k)) • ∑ b, ((p).q (b*a) : k) • v' b := by
  have square := exponent_two_of_braiding I χ H c
  rw [crossing_eq_sum_clocks I χ H c]
  simp only [map_smul, map_sum, h]
  congr 1
  let F (b : A) := ((p).q (b*a) : k) • v' b
  calc
    _ = ∑ x : A, F (x*a) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [F, mul_assoc, square a, mul_one, inv_eq_of_mul_eq_one_right (square x)]
    _ = ∑ b, F b := (Group.mulRight_bijective a).sum_comp F

/-- Odd red power, odd paper site: multiply the actual splitting diagram by
the crossing eigenvalue at the ratio of the two adjacent prefixes. -/
theorem oddPower_oddSite (r : ℕ) (j : Fin (r+1)) (a : Fin (r+1) → A) :
    compQ D (Jₒ (r+1) a) (place D (2*r+1) ⟨2*j.val, by omega⟩ (redCrossing I χ c)) =
      (((p).β : k) / ((p).q ((prefixLabel 1 a j.val)⁻¹ * a j) : k)) • Jₒ (r+1) a :=
  crossing_clock I χ H c _ _ _ (fun x => odd_clock I χ H r j x a)

/-- Odd red power, even paper site: replace precisely the selected prefix. -/
theorem oddPower_evenSite (r : ℕ) (j : Fin (r+1)) (a : Fin (r+1) → A) :
    compQ D (Jₒ (r+1) a) (place D (2*r+1) ⟨2*j.val+1, by omega⟩ (redCrossing I χ c)) =
      (τ / ((p).β : k)) • ∑ b, ((p).q (b*a j) : k) • Jₒ (r+1) (Function.update a j b) :=
  crossing_shift I χ H c _ _ (a j) _ (fun x => odd_shift I χ H r j x a)

/-- Even red power, odd paper site, including the two-strand word. The first
prefix is the local identity and the last prefix is the fixed root t. -/
theorem evenPower_oddSite (r : ℕ) (j : Fin (r+1)) (t : A) (a : Fin r → A) :
    compQ D (Jₑ r t a) (place D (2*r) ⟨2*j.val, by omega⟩ (redCrossing I χ c)) =
      (((p).β : k) / ((p).q ((prefixLabel t a j.val)⁻¹ * prefixLabel t a (j.val+1)) : k)) • Jₑ r t a :=
  crossing_clock I χ H c _ _ _ (fun x => even_clock I χ H r j x t a)

/-- Even red power, even paper site: the superposition changes one free
prefix while the endpoint root and all other prefixes are unchanged. -/
theorem evenPower_evenSite (r : ℕ) (j : Fin r) (t : A) (a : Fin r → A) :
    compQ D (Jₑ r t a) (place D (2*r) ⟨2*j.val+1, by omega⟩ (redCrossing I χ c)) =
      (τ / ((p).β : k)) • ∑ b, ((p).q (b*a j) : k) • Jₑ r t (Function.update a j b) :=
  crossing_shift I χ H c _ _ (a j) _ (fun x => even_shift I χ H r j x t a)

end TYSemigroups.Diagram.RedPath
