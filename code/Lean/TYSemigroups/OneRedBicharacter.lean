import TYSemigroups.FusionSemisimplicityBlackClass
import TYSemigroups.GroupIdeal

/-! # Multiplicativity of the actual mixed associator (§4C)

The pentagons on a,b,m,c and a,m,b,c cancel the scalar of the black
fusion vertex. Thus χ is multiplicative before any choice of normal gauge.
The black labels can belong to a nonunital semigroup. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.BlackAssociator
noncomputable section
variable {S k C : Type*} [Semigroup S] [Field k] [Category C] [Preadditive C] [Linear k C]
    [IsAlgClosed k] [HasKernels C]
variable (P : Semigroupal C) (X : S → C)
    (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))
    (m : C) (L : ∀ a, P.tensor (X a) m ≅ m) (R : ∀ a, P.tensor m (X a) ≅ m)
    [Simple m] [FiniteDimensional k (m ⟶ m)]

private theorem schurRatio {T : C} (l r : T ≅ m) :
    ∃ d : kˣ, r.hom = (d : k) • l.hom := by
  obtain ⟨d,hd⟩ := endomorphism_simple_eq_smul_id k (l.inv ≫ r.hom)
  have nz : d ≠ 0 := by
    intro h
    exact (isIso_iff_nonzero (l.inv ≫ r.hom)).mp (by infer_instance) (by simpa [h] using hd.symm)
  refine ⟨Units.mk0 d nz, ?_⟩
  simpa using (congrArg (fun f => l.hom ≫ f) hd).symm

private def mixedLeftTree (a b : S) := P.tensorCongr (L a) (Iso.refl (X b)) ≪≫ R b
private def mixedRightTree (a b : S) :=
  P.assocIso (X a) m (X b) ≪≫ P.tensorCongr (Iso.refl _) (R b) ≪≫ L a
private def rightAbsLeftTree (a b : S) := P.tensorCongr (R a) (Iso.refl (X b)) ≪≫ R b
private def rightAbsRightTree (a b : S) :=
  P.assocIso m (X a) (X b) ≪≫ P.tensorCongr (Iso.refl _) (v a b) ≪≫ R (a*b)

/-- The entry χ(a,b) of the categorical associator on a,m,b in the fusion bases. -/
def oneRedCharacter (a b : S) : kˣ :=
  (schurRatio (k:=k) m (mixedLeftTree P X m L R a b) (mixedRightTree P X m L R a b)).choose

/-- The entry v(a,b) of the categorical associator on m,a,b. -/
def rightAbsorptionCoefficient (a b : S) : kˣ :=
  (schurRatio (k:=k) m (rightAbsLeftTree P X m R a b) (rightAbsRightTree P X v m R a b)).choose

omit [Semigroup S] in
theorem oneRedCharacter_change (a b : S) :
    (P.assocIso (X a) m (X b)).hom ≫ P.tensorMap (𝟙 _) (R b).hom ≫ (L a).hom =
      (oneRedCharacter (k:=k) P X m L R a b : k) • (P.tensorMap (L a).hom (𝟙 _) ≫ (R b).hom) := by
  simpa [mixedRightTree, mixedLeftTree, oneRedCharacter] using
    (schurRatio (k:=k) m (mixedLeftTree P X m L R a b) (mixedRightTree P X m L R a b)).choose_spec

theorem rightAbsorption_change (a b : S) :
    (P.assocIso m (X a) (X b)).hom ≫ P.tensorMap (𝟙 _) (v a b).hom ≫ (R (a*b)).hom =
      (rightAbsorptionCoefficient (k:=k) P X v m R a b : k) •
        (P.tensorMap (R a).hom (𝟙 _) ≫ (R b).hom) := by
  simpa [rightAbsRightTree, rightAbsLeftTree, rightAbsorptionCoefficient] using
    (schurRatio (k:=k) m (rightAbsLeftTree P X m R a b) (rightAbsRightTree P X v m R a b)).choose_spec

omit [HasKernels C] [IsAlgClosed k] [FiniteDimensional k (m ⟶ m)] in
private theorem cancelTree {T : C} (i : T ≅ m) {d d' : kˣ}
    (h : (d:k) • i.hom = (d':k) • i.hom) : d = d' := by
  apply Units.ext
  have hn : i.hom ≠ 0 := by
    intro hz
    exact id_nonzero m (by simpa only [hz, comp_zero] using i.inv_hom_id.symm)
  exact smul_left_injective k hn h

variable (lin : TensorScalars P k)
include lin v in
theorem oneRedCharacter_mul_left (a b c : S) :
    oneRedCharacter (k:=k) P X m L R (a*b) c =
      oneRedCharacter (k:=k) P X m L R a c * oneRedCharacter (k:=k) P X m L R b c := by
  let χ := oneRedCharacter (k:=k) P X m L R
  let u := absorptionCoefficient (k:=k) P X v m L
  have ueq (a b : S) := absorption_change (k:=k) P X v m L (a:=a) (b:=b) rfl
  simp only [vertex, eqToIso_refl, Iso.trans_refl] at ueq
  have h := contract_pentagon P lin (v a b).hom (L b).hom (R c).hom (L (a*b)).hom (L a).hom
    (R c).hom (L b).hom (R c).hom (L a).hom (L (a*b)).hom
    (u a b) (χ a c) (χ b c) (χ (a*b) c) (u a b)
    (ueq a b) (oneRedCharacter_change P X m L R a c) (oneRedCharacter_change P X m L R b c)
    (oneRedCharacter_change P X m L R (a*b) c) (ueq a b)
  let T := P.tensorCongr (P.tensorCongr (v a b) (Iso.refl m) ≪≫ L (a*b)) (Iso.refl (X c)) ≪≫ R c
  have eq := cancelTree m T (d:=χ b c * χ a c * u a b) (d':=u a b * χ (a*b) c) h
  apply mul_right_cancel (b:=u a b)
  simpa only [mul_comm, mul_left_comm, mul_assoc, χ] using eq.symm

include lin v in
theorem oneRedCharacter_mul_right (a b c : S) :
    oneRedCharacter (k:=k) P X m L R a (b*c) =
      oneRedCharacter (k:=k) P X m L R a b * oneRedCharacter (k:=k) P X m L R a c := by
  let χ := oneRedCharacter (k:=k) P X m L R
  let w := rightAbsorptionCoefficient (k:=k) P X v m R
  have h := contract_pentagon P lin (L a).hom (R b).hom (v b c).hom (R b).hom (L a).hom
    (R c).hom (R (b*c)).hom (R c).hom (L a).hom (R (b*c)).hom
    (χ a b) (χ a c) (w b c) (w b c) (χ a (b*c))
    (oneRedCharacter_change P X m L R a b) (oneRedCharacter_change P X m L R a c)
    (rightAbsorption_change P X v m R b c) (rightAbsorption_change P X v m R b c)
    (oneRedCharacter_change P X m L R a (b*c))
  let T := P.tensorCongr (P.tensorCongr (L a) (Iso.refl (X b)) ≪≫ R b) (Iso.refl (X c)) ≪≫ R c
  have eq := cancelTree m T (d:=w b c * χ a c * χ a b) (d':=χ a (b*c) * w b c) h
  apply mul_right_cancel (b:=w b c)
  simpa only [mul_comm, mul_left_comm, mul_assoc, χ] using eq.symm
variable {A : Type*} [Group A] (I : GroupIdeal A S)
include v lin in
theorem oneRedCharacter_localUnit_left (s : S) :
    oneRedCharacter (k:=k) P X m L R I.localUnit s = 1 := by
  apply mul_left_cancel (a:=oneRedCharacter (k:=k) P X m L R I.localUnit s)
  have he : I.localUnit * I.localUnit = I.localUnit := I.localUnit_mul_incl 1
  simpa only [he, mul_one] using
    (oneRedCharacter_mul_left P X v m L R lin I.localUnit I.localUnit s).symm

include v lin in
theorem oneRedCharacter_localUnit_right (s : S) :
    oneRedCharacter (k:=k) P X m L R s I.localUnit = 1 := by
  apply mul_left_cancel (a:=oneRedCharacter (k:=k) P X m L R s I.localUnit)
  have he : I.localUnit * I.localUnit = I.localUnit := I.localUnit_mul_incl 1
  simpa only [he, mul_one] using
    (oneRedCharacter_mul_right P X v m L R lin s I.localUnit I.localUnit).symm

include v lin in
/-- The mixed coefficient of two ambient labels factors through the group
ideal retraction, even when the ambient semigroup has no unit. -/
theorem oneRedCharacter_retraction (s t : S) :
    oneRedCharacter (k:=k) P X m L R (I.incl (I.retraction s)) (I.incl (I.retraction t)) =
      oneRedCharacter (k:=k) P X m L R s t := by
  rw [I.incl_retraction, I.incl_retraction, oneRedCharacter_mul_left P X v m L R lin,
    oneRedCharacter_localUnit_left P X v m L R lin I, mul_one,
    oneRedCharacter_mul_right P X v m L R lin, oneRedCharacter_localUnit_right P X v m L R lin I, mul_one]

/-- The bicharacter on the group ideal, extracted from the actual associator. -/
def oneRedPairing : A →* (A →* kˣ) where
  toFun a := {
    toFun := fun b => oneRedCharacter (k:=k) P X m L R (I.incl a) (I.incl b)
    map_one' := oneRedCharacter_localUnit_right P X v m L R lin I _
    map_mul' := by
      intro b c
      rw [map_mul, oneRedCharacter_mul_right P X v m L R lin] }
  map_one' := MonoidHom.ext fun b => oneRedCharacter_localUnit_left P X v m L R lin I _
  map_mul' := by
    intro a b
    apply MonoidHom.ext
    intro c
    change oneRedCharacter (k:=k) P X m L R (I.incl (a*b)) _ = _ * _
    rw [map_mul, oneRedCharacter_mul_left P X v m L R lin]
    rfl

end
end TYSemigroups.BlackAssociator
