import TYSemigroups.TYParameterRecognition

/-! # Reading the two invariants without unit-normalized vertices

For arbitrary absorption maps, the middle entry d(1,1) compensates the
change of basis in the three-red entry T(1,1). Their product is intrinsic.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
open VertexGauge BlackAssociator TYParameters
noncomputable section
variable {G k : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k] (P : Realization G k)
  (v : ∀ a b : G, P.strand (some a) ⊗ P.strand (some b) ≅ P.strand (some (a*b)))
  (L : ∀ a : G, P.strand (some a) ⊗ P.strand none ≅ P.strand none)
  (R : ∀ a : G, P.strand none ⊗ P.strand (some a) ≅ P.strand none)
  (s : P.strand none ⊗ P.strand none ≅ ⨁ fun a : G => P.strand (some a))
local notation "m" => P.strand none
local notation "X" => (fun a : G => P.strand (some a))
local notation "r" => TYChannels.raw (k:=k) P.strand v L R s P.labels
local notation "p" => (s.hom ≫ biproduct.π X (1:G))
local notation "i" => (biproduct.ι X (1:G) ≫ s.inv)
local notation "L₀" => (initialLeft P.unit m)
local notation "R₀" => (initialRight P.unit m)

/-- Schur's scalar in the mixed triple equals the raw entry in every basis. -/
theorem pairingValue_eq_raw (a b : G) : P.pairingValue a b = ((r).chi a b : k) := by
  apply smul_left_injective k (id_nonzero m)
  dsimp only
  have h := raw_scalar (k:=k) P.strand v L R s P.labels
    (a:=some a) (b:=none) (c:=some b) (t:=none) (e:=none) (j:=none) rfl rfl rfl rfl
  have ht := ChannelAssociator.entry_eq (k:=k) P.strand (proj P.strand v L R s)
    (incl P.strand v L R s) (some a) none (some b) none none none
  rw [h] at ht
  refine (Classical.choose_spec (endomorphism_simple_eq_smul_id k _)).trans
    ((mixed_independent (k:=k) (L a) (P.blackRed a) (R b) (P.redBlack b)).trans ?_)
  simpa [RawCoefficients.scalar,ChannelAssociator.splittingLeft,ChannelAssociator.fusionRight,
    incl,proj,contraction,Category.assoc] using ht.symm

omit [IsAlgClosed k] in
private theorem unitTriangle :
    (α_ m (X 1) m).hom ≫ m ◁ (L₀).hom = (R₀).hom ▷ m := by
  simp only [initialLeft,initialRight,Iso.trans_hom,tensorIso_hom,Iso.refl_hom,tensorHom_id,id_tensorHom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  rw [← associator_naturality_middle_assoc,triangle]

/-- With no unit condition on any vertex, the intrinsic red-square invariant is
the product of the middle (m,1,m) and the three-red (1,1) entries. -/
theorem unitValue_eq_raw : P.unitValue = ((r).d 1 1 : k) * (r).T 1 1 := by
  let d := (TYChannels.raw (k:=k) P.strand v L R s P.labels).d 1 1
  let T := (TYChannels.raw (k:=k) P.strand v L R s P.labels).T 1 1
  obtain ⟨l,lh,li⟩ := iso_ratio (k:=k) L₀ (L 1)
  obtain ⟨q,qh,_⟩ := iso_ratio (k:=k) R₀ (R 1)
  have md := middleChannel_change (k:=k) (Semigroupal.ofMonoidal P.C) X m L R s
    (fun h => Option.some.inj (P.labels h)) (1:G) 1
  change _ = (d:k) • _ at md
  simp only [Semigroupal.ofMonoidal, id_tensorHom, tensorHom_id, squareProjection, lh, qh,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,Linear.smul_comp,
    Linear.comp_smul,smul_smul, ← Category.assoc (α_ _ _ _).hom,unitTriangle P] at md
  have nz : ((R₀).hom ▷ m) ≫ p ≠ 0 := by
    intro hz
    have eq := congrArg (fun g => (i ≫ ((R₀).inv ▷ m)) ≫ g) hz
    exact id_nonzero (X 1) (by simpa [Category.assoc, ← comp_whiskerRight_assoc] using eq)
  have ratio : (l:k) = (d:k) * q := smul_left_injective k nz md
  have tr := ThreeRedExtraction.associatorMatrix_entry (k:=k) (ThreeRedExtraction.splittingOfIso s) L R 1 1
  change T • 𝟙 m = _ at tr
  change P.unitValue = (d:k)*T
  apply smul_left_injective k (id_nonzero m)
  dsimp only
  have value : P.unitValue • 𝟙 m = contraction (L₀).inv i p (R₀).hom :=
    (Classical.choose_spec (endomorphism_simple_eq_smul_id k _)).trans (unit_independent (k:=k) X
      (fun h => Option.some.inj (P.labels h)) s 1 L₀ R₀
      (biproduct.ι X 1 ≫ P.redSquare.inv) (P.redSquare.hom ≫ biproduct.π X 1) (by simp))
  rw [value, ← smul_smul, tr]
  simp only [ThreeRedExtraction.splittingOfIso,li,qh, Linear.smul_comp,Linear.comp_smul,
    smul_smul,Category.assoc,contraction]
  rw [show (d:k) * ((q:k) * (l:k)⁻¹) = 1 by rw [← mul_assoc,← ratio, mul_inv_cancel₀ (Units.ne_zero l)],one_smul]

section Normal
variable {A : Type*} [CommGroup A] [Fintype A] (M : Realization A k)
    (χ : TYBicharacter A k) (τ : k)

/-- Reading parameters from a normal table requires no separate hypotheses
on the unit vertices. The correction factor d(1,1) is one in this table. -/
theorem parameters_of_normal_table
    (v' : ∀ a b : A, M.strand (some a) ⊗ M.strand (some b) ≅ M.strand (some (a*b)))
    (L' : ∀ a : A, M.strand (some a) ⊗ M.strand none ≅ M.strand none)
    (R' : ∀ a : A, M.strand none ⊗ M.strand (some a) ≅ M.strand none)
    (s' : M.strand none ⊗ M.strand none ≅ ⨁ fun a : A => M.strand (some a))
    (h : TYChannels.raw M.strand v' L' R' s' M.labels =
      RawCoefficients.normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ)) :
    (∀ a b, M.pairingValue a b = χ.value a b) ∧ M.unitValue = τ := by
  constructor
  · intro a b
    rw [pairingValue_eq_raw M v' L' R' s', h]
    rfl
  · rw [unitValue_eq_raw M v' L' R' s', h]
    simp [RawCoefficients.normalized,TYBicharacter.fourier]

end Normal

end
end TYSemigroups.TYChannels.Realization
