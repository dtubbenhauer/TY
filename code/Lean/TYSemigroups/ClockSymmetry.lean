import TYSemigroups.RedCrossingSquare

/-! A symmetry of the bicharacter need not preserve a chosen refinement.
The compensating character q(Fx)/q(x) gives an action on the actual clock
presentation which fixes all placed positive and negative red crossings. -/

namespace TYSemigroups.Diagram.ClockSymmetry

open RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ

private def ratio (p : χ.BraidingParameters τ) (F : A ≃* A) (x : A) : k :=
  (p.q (F x) : k) / (p.q x : k)

private theorem ratio_mul (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (x y : A) :
    ratio χ p F (x*y) = ratio χ p F x * ratio χ p F y := by
  simp only [ratio, map_mul, p.twist, Units.val_mul]
  change (_ * _ * χ.value (F x) (F y)) / (_ * _ * χ.value x y) = _
  rw [pres]
  field_simp [(χ.pairing x y).ne_zero, TYBicharacter.value]
  ring

private theorem twisted_laws {B : Type*} [Ring B] [Algebra k B] {m : ℕ}
    {v : Fin m → A → B} (h : ClockPresentation.Laws χ v)
    (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) :
    ClockPresentation.Laws χ (fun i x => ratio χ p F x • v i (F x)) := by
  constructor
  · intro i
    simp [ratio, p.toRefinement.q_one, h.one]
  · intro i x y
    simp only [smul_mul_smul_comm, h.mul, map_mul, ratio_mul χ p F pres]
  · intro i j hij x y
    simp only [smul_mul_smul_comm, h.adjacent i j hij (F x) (F y), pres, smul_smul]
    apply congrArg (fun r : k => r • (v j (F y) * v i (F x)))
    ring
  · intro i j hij x y
    simp only [smul_mul_smul_comm, h.distant i j hij (F x) (F y)]
    rw [mul_comm (ratio χ p F x) (ratio χ p F y)]

/-- The character-twisted relabelling homomorphism on End(m^(d+2)), defined
from the proved presentation without assuming that the isometry acts on diagrams. -/
noncomputable def action (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) :
    B D d →ₐ[k] B D d :=
  (ClockPresentation.lift (twisted_laws χ (diagram_laws I χ H d) p F pres)).comp
    (presentationEquiv I χ H d).symm.toAlgHom

theorem action_u (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (i : Fin (d+1)) (x : A) :
    action I χ H p F pres d (u D χ d i x) =
      ((p.q (F x) : k) / (p.q x : k)) • u D χ d i (F x) := by
  change ClockPresentation.lift _ ((presentationEquiv I χ H d).symm (u D χ d i x)) = _
  rw [← presentationEquiv_generator I χ H d i x, AlgEquiv.symm_apply_apply]
  exact ClockPresentation.lift_generator _ _ _

theorem action_u_fixed (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (i : Fin (d+1))
    (x : A) (hx : F x = x) : action I χ H p F pres d (u D χ d i x) = u D χ d i x := by
  rw [action_u, hx, div_self (p.q x).ne_zero, one_smul]

private theorem action_comp_inverse (p : χ.BraidingParameters τ) (F G : A ≃* A)
    (presF : ∀ x y, χ.value (F x) (F y) = χ.value x y)
    (presG : ∀ x y, χ.value (G x) (G y) = χ.value x y)
    (inv : ∀ x, F (G x) = x) (d : ℕ) :
    (action I χ H p F presF d).comp (action I χ H p G presG d) = AlgHom.id k (B D d) := by
  let E := presentationEquiv I χ H d
  let f := (action I χ H p F presF d).comp (action I χ H p G presG d)
  have he : f.comp E.toAlgHom = (AlgHom.id k (B D d)).comp E.toAlgHom := by
    apply ClockPresentation.hom_ext
    intro i x
    simp only [f, E, AlgHom.comp_apply, AlgHom.id_apply, AlgEquiv.coe_algHom,
      presentationEquiv_generator, action_u, map_smul, smul_smul, inv]
    have cancel : ((p.q (G x) : k) / (p.q x : k)) *
        ((p.q x : k) / (p.q (G x) : k)) = 1 := by field_simp
    rw [cancel, one_smul]
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := E.surjective y
  exact DFunLike.congr_fun he x

/-- The relabelling is an automorphism, with inverse obtained by using the
inverse group isometry in the same construction. -/
noncomputable def actionEquiv (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) : B D d ≃ₐ[k] B D d := by
  have hsymm (x y : A) : χ.value (F.symm x) (F.symm y) = χ.value x y := by
    simpa only [F.apply_symm_apply] using (pres (F.symm x) (F.symm y)).symm
  exact AlgEquiv.ofAlgHom (action I χ H p F pres d) (action I χ H p F.symm hsymm d)
    (action_comp_inverse I χ H p F F.symm pres hsymm F.apply_symm_apply d)
    (action_comp_inverse I χ H p F.symm F hsymm pres F.symm_apply_apply d)

@[simp] theorem actionEquiv_apply (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (f : B D d) :
    actionEquiv I χ H p F pres d f = action I χ H p F pres d f := rfl

omit [Fintype S] in
include H in
/-- Fourier expansion of the diagonal with red-channel weights, on every site. -/
theorem spectral_fourier (R : Relations I k) (p : χ.BraidingParameters τ) (d : ℕ) (i : Fin (d+1)) :
    (∑ a, ((p.β : k) / (p.q a : k)) • e R d i a) =
      ((p.β : k) / p.toRefinement.gauss) • ∑ x : A, (p.q x : k) • u R χ d i x := by
  classical
  have expand : (∑ x : A, (p.q x : k) • u R χ d i x) =
      ∑ a : A, (p.toRefinement.gauss / (p.q a : k)) • e R d i a := by
    simp only [u, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_smul, ← p.toRefinement.gauss_shift]
    apply congrArg (fun z : k => z • e R d i a)
    exact Finset.sum_congr rfl fun x _ => by rw [χ.value_symm x a]
  rw [expand, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul]
  apply congrArg (fun r : k => r • e R d i a)
  field_simp [p.toRefinement.gauss_ne_zero H]

/-- The q-weighted Fourier sum at a single site is invariant. -/
theorem action_weighted_clocks (p : χ.BraidingParameters τ) (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (i : Fin (d+1)) :
    action I χ H p F pres d (∑ x : A, (p.q x : k) • u D χ d i x) =
      ∑ x : A, (p.q x : k) • u D χ d i x := by
  simp only [map_sum, map_smul, action_u, smul_smul]
  have w (x : A) : (p.q x : k) * ((p.q (F x) : k) / (p.q x : k)) = p.q (F x) := by
    field_simp
  simp_rw [w]
  exact F.toEquiv.sum_comp (fun x => (p.q x : k) • u D χ d i x)

variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "p" => Braiding.parametersOfDiagram I χ H c

/-- The Fourier expansion belongs to the actual diagram endomorphism algebra. -/
theorem placed_crossing_fourier (d : ℕ) (i : Fin (d+1)) :
    place D d i (Braiding.redCrossing I χ c) =
      (((p).β : k) / (p).toRefinement.gauss) • ∑ x : A, ((p).q x : k) • u D χ d i x := by
  rw [Braiding.redCrossing_eq_sum I χ H c, map_sum]
  simp only [map_smul]
  exact spectral_fourier I χ H D p d i

/-- The twisted isometry fixes the actual positive red crossing at every site. -/
theorem action_placed_crossing (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (i : Fin (d+1)) :
    action I χ H p F pres d (place D d i (Braiding.redCrossing I χ c)) =
      place D d i (Braiding.redCrossing I χ c) := by
  simp only [placed_crossing_fourier I χ H c d i, map_smul, action_weighted_clocks]

/-- The negative red crossing is fixed as the inverse of the same placed unit. -/
theorem action_placed_inverse_crossing (F : A ≃* A)
    (pres : ∀ x y, χ.value (F x) (F y) = χ.value x y) (d : ℕ) (i : Fin (d+1)) :
    action I χ H p F pres d (place D d i (Braiding.redCrossingUnit I χ c).inv) =
      place D d i (Braiding.redCrossingUnit I χ c).inv := by
  let g := action I χ H p F pres d
  let b := Units.map (place D d i).toMonoidHom (Braiding.redCrossingUnit I χ c)
  have hb : Units.map g.toMonoidHom b = b :=
    Units.ext (action_placed_crossing I χ H c F pres d i)
  change ((Units.map g.toMonoidHom b⁻¹ : (B D d)ˣ) : B D d) = (b⁻¹ : (B D d)ˣ)
  rw [map_inv, hb]

end TYSemigroups.Diagram.ClockSymmetry
