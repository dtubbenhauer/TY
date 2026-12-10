import TYSemigroups.TYParameterUnit
import TYSemigroups.TYLabelRecognition
import TYSemigroups.UnitalCategoricalFourier

/-! # Intrinsic parameters of a TY realization

The mixed associator contraction and the three-red unit-channel contraction
are invariants of the actual linear monoidal category with its simple labels.
The black label permutation is recovered from the equivalence.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
open VertexGauge TYParameters BlackAssociator
noncomputable section
variable {A B k : Type*} [Group A] [Group B] [Fintype A] [Fintype B] [Field k] [IsAlgClosed k]
variable (M : Realization A k) (N : Realization B k)

private def readScalar {m : M.C} [Simple m] (f : m ⟶ m) : k :=
  (endomorphism_simple_eq_smul_id k f).choose

private theorem readScalar_eq {m : M.C} [Simple m] (f : m ⟶ m) : M.readScalar f • 𝟙 m = f :=
  (endomorphism_simple_eq_smul_id k f).choose_spec

/-- Mixed contraction read directly on source and target absorption vertices. -/
def pairingValue (a b : A) : k :=
  M.readScalar (contraction (M.redBlack b).inv (M.blackRed a).inv (M.redBlack b).hom (M.blackRed a).hom)

/-- The three-red overlap at the unit is measured using the actual unitors,
without normalizing either of the initially specified absorption isomorphisms. -/
def unitValue : k := M.readScalar
  (contraction (initialLeft M.unit (M.strand none)).inv
    (biproduct.ι (fun a : A => M.strand (some a)) 1 ≫ M.redSquare.inv) (M.redSquare.hom ≫ biproduct.π (fun a : A => M.strand (some a)) 1)
    (initialRight M.unit (M.strand none)).hom)

variable (E : M.C ≌ N.C) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Every actual linear monoidal equivalence preserves both parameters, even
for a one-element black group. -/
theorem preservesParameters :
    (∀ a b, N.pairingValue (M.inducedGroupEquiv N E a) (M.inducedGroupEquiv N E b) = M.pairingValue a b) ∧
      N.unitValue = M.unitValue := by
  let φ := M.inducedGroupEquiv N E
  let m := M.strand none
  let m' := N.strand none
  let d : E.functor.obj m ≅ m' := M.inducedStrandIso N E none
  constructor
  · intro a b
    apply smul_left_injective k (id_nonzero m')
    dsimp only
    exact (readScalar_eq N _).trans (mixed_scalar_transport E.functor (M.inducedStrandIso N E (some a)) d
      (M.inducedStrandIso N E (some b)) (M.blackRed a) (M.redBlack b) (N.blackRed (φ a)) (N.redBlack (φ b))
      (readScalar_eq M _).symm)
  · apply smul_left_injective k (id_nonzero m')
    dsimp only
    refine (readScalar_eq N _).trans (unit_scalar_transport (k:=k) (fun a : B => N.strand (some a))
      (fun h => Option.some.inj (N.labels h)) E.functor d 1 M.unit N.unit
      (initialLeft M.unit m) (initialRight M.unit m) (initialLeft N.unit m') (initialRight N.unit m')
      ?_ ?_ ?_ ?_ (biproduct.ι (fun a : A => M.strand (some a)) 1 ≫ M.redSquare.inv) (M.redSquare.hom ≫ biproduct.π (fun a : A => M.strand (some a)) 1)
      (by simp) N.redSquare (readScalar_eq M _).symm)
    all_goals simp [initialLeft,initialRight]

section Coordinates
variable {G : Type*} [CommGroup G] [Fintype G] (P : Realization G k)
    (v : ∀ a b : G, P.strand (some a) ⊗ P.strand (some b) ≅ P.strand (some (a*b)))
    (L : ∀ a : G, P.strand (some a) ⊗ P.strand none ≅ P.strand none)
    (R : ∀ a : G, P.strand none ⊗ P.strand (some a) ≅ P.strand none)
    (s : P.strand none ⊗ P.strand none ≅ ⨁ fun a : G => P.strand (some a))
    (χ : TYBicharacter G k) (τ : k)
    (hu : UnitVertices (fun a : G => P.strand (some a)) (P.strand none) v L R P.unit)
    (hraw : raw P.strand v L R s P.labels =
        RawCoefficients.normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b) (χ.fourier τ))

include hraw hu in
/-- The parameters read without any choices of normal gauge agree with the
bicharacter and Fourier normalization of every unital Fourier basis. -/
theorem parameters_eq_fourier : (∀ a b, P.pairingValue a b = χ.value a b) ∧ P.unitValue = τ := by
  let m := P.strand none
  constructor
  · intro a b
    apply smul_left_injective k (id_nonzero m)
    dsimp only
    have h := raw_scalar (k:=k) P.strand v L R s P.labels
      (a:=some a) (b:=none) (c:=some b) (e:=none) (j:=none) (t:=none) rfl rfl rfl rfl
    rw [hraw] at h
    have h' := ChannelAssociator.entry_eq (k:=k) P.strand (proj P.strand v L R s)
      (incl P.strand v L R s) (some a) none (some b) none none none
    rw [h] at h'
    refine (readScalar_eq P _).trans ((mixed_independent (k:=k) (L a) (P.blackRed a)
      (R b) (P.redBlack b)).trans ?_)
    simpa [RawCoefficients.scalar, RawCoefficients.normalized, TYBicharacter.value,
      ChannelAssociator.splittingLeft, ChannelAssociator.fusionRight, incl,proj,contraction,
      Category.assoc] using h'.symm
  · apply smul_left_injective k (id_nonzero m)
    dsimp only
    have h : ThreeRedExtraction.associatorMatrix (k:=k) (ThreeRedExtraction.splittingOfIso s) L R 1 1 = τ := by
      have h' := congrArg (fun t => RawCoefficients.T t 1 1) hraw
      simpa [raw, RawCoefficients.normalized, TYBicharacter.fourier] using h'
    have ht := ThreeRedExtraction.associatorMatrix_entry (k:=k) (ThreeRedExtraction.splittingOfIso s) L R 1 1
    rw [h] at ht
    have hl : L 1 = initialLeft P.unit m := by
      ext
      simpa [initialLeft] using hu.redLeft
    have hr : R 1 = initialRight P.unit m := by
      ext
      simpa [initialRight] using hu.redRight
    rw [hl,hr] at ht
    refine (readScalar_eq P _).trans ((unit_independent (k:=k) (fun a : G => P.strand (some a))
      (fun h => Option.some.inj (P.labels h)) s 1 (initialLeft P.unit m) (initialRight P.unit m)
      (biproduct.ι (fun a : G => P.strand (some a)) 1 ≫ P.redSquare.inv) (P.redSquare.hom ≫ biproduct.π (fun a : G => P.strand (some a)) 1) (by simp)).trans ?_)
    simpa [contraction,ThreeRedExtraction.splittingOfIso,Category.assoc] using ht.symm

/-- A normal Fourier coordinate system for the actual associator, with all
unit morphisms fixed at the chosen identification of the tensor unit. -/
def HasFourierBasis (datum : TYBicharacter G k × k) : Prop :=
  ∃ (v : ∀ a b : G, P.strand (some a) ⊗ P.strand (some b) ≅ P.strand (some (a*b)))
    (L : ∀ a : G, P.strand (some a) ⊗ P.strand none ≅ P.strand none)
    (R : ∀ a : G, P.strand none ⊗ P.strand (some a) ≅ P.strand none)
    (s : P.strand none ⊗ P.strand none ≅ ⨁ fun a : G => P.strand (some a)),
    UnitVertices (fun a : G => P.strand (some a)) (P.strand none) v L R P.unit ∧
    (Fintype.card G : k)*datum.2^2=1 ∧ raw P.strand v L R s P.labels =
      RawCoefficients.normalized (fun a b => datum.1.pairing a b) (fun a b => datum.1.pairing a b)
        (datum.1.fourier datum.2)

private theorem canonical_fourier {d : TYBicharacter G k × k} (h : P.HasFourierBasis d) :
    (∀ a b, P.pairingValue a b = d.1.value a b) ∧ P.unitValue = d.2 := by
  obtain ⟨v,L,R,s,hu,_,hraw⟩ := h
  exact parameters_eq_fourier P v L R s d.1 d.2 hu hraw

/-- The full associator has a normal Fourier basis for exactly one labelled
pair (bicharacter, scalar), including for a single black label. -/
theorem existsUnique_fourier_data : ∃! d : TYBicharacter G k × k, P.HasFourierBasis d := by
  obtain ⟨v,L,R,s,χ,τ,hu,hn,hraw⟩ := exists_unital_categorical_fourier_data (k:=k)
    P.strand P.blackBlack P.blackRed P.redBlack P.redSquare P.labels P.unit
  have h : P.HasFourierBasis (χ,τ) := ⟨v,L,R,s,hu,hn,hraw⟩
  refine ⟨(χ,τ),h,?_⟩
  rintro ⟨χ',τ'⟩ h'
  obtain ⟨old,ot⟩ := canonical_fourier P h
  obtain ⟨new,nt⟩ := canonical_fourier P h'
  apply Prod.ext _ (nt.symm.trans ot)
  change χ'=χ
  have eq : χ'.pairing=χ.pairing := MonoidHom.ext fun a => MonoidHom.ext fun b =>
    Units.ext ((new a b).symm.trans (old a b))
  cases χ'
  cases χ
  cases eq
  rfl

end Coordinates
end
end TYSemigroups.TYChannels.Realization
