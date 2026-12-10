import TYSemigroups.OneRedBicharacter
import TYSemigroups.PivotalSimpleTrace

/-! # Raw two-red recoupling coefficients of a split TY product

Take a binary splitting of m ⊗ m with one copy of each black simple. Schur's
lemma singles out the unique admissible channel. The initial coefficients B
and E below use the child channel as index, so their total channel is a*b.
-/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.BlackAssociator
noncomputable section
variable {A k C : Type*} [Group A] [Field k] [Category C] [Preadditive C] [Linear k C]
    [IsAlgClosed k] [HasKernels C]
variable (P : Semigroupal C) (X : A → C) (m : C) [HasBiproduct X]
    (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))
    (L : ∀ a, P.tensor (X a) m ≅ m) (R : ∀ a, P.tensor m (X a) ≅ m)
    (sq : P.tensor m m ≅ ⨁ X) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    (labels : ∀ {a b}, (X a ≅ X b) → a = b) (lin : TensorScalars P k)

def squareProjection (a : A) : P.tensor m m ⟶ X a := sq.hom ≫ biproduct.π X a

private local instance epiSquare (a : A) : IsSplitEpi (squareProjection P X m sq a) :=
  inferInstanceAs (IsSplitEpi (sq.hom ≫ biproduct.π X a))

private local instance epiTensor {U V Y Z : C} (f : U ⟶ V) (g : Y ⟶ Z)
    [IsSplitEpi f] [IsSplitEpi g] : IsSplitEpi (P.tensorMap f g) :=
  ⟨⟨⟨P.tensorMap (section_ f) (section_ g), by rw [← P.tensor_comp]; simp [P.tensor_id]⟩⟩⟩

include labels in
omit [Group A] in
private theorem squareRatio {Y : C} {x : A} (T : Y ≅ P.tensor m m) (f : Y ⟶ X x)
    [IsSplitEpi f] : ∃ d : kˣ, f = (d:k) • (T.hom ≫ squareProjection P X m sq x) := by
  classical
  let W := T ≪≫ sq
  let g : (⨁ X) ⟶ X x := W.inv ≫ f
  obtain ⟨d,hd⟩ := endomorphism_simple_eq_smul_id k (biproduct.ι X x ≫ g)
  have eq : g = d • biproduct.π X x := by
    apply biproduct.hom_ext'
    intro y
    by_cases h : y = x
    · subst y
      simpa using hd.symm
    · have z : biproduct.ι X y ≫ g = 0 := by
        by_contra n
        letI := isIso_of_hom_simple n
        exact h (labels (asIso (biproduct.ι X y ≫ g)))
      simp [z, biproduct.ι_π, h]
  have eq' : f = d • (T.hom ≫ squareProjection P X m sq x) := by
    simpa [W,g,squareProjection] using congrArg (fun u => W.hom ≫ u) eq
  have nz : d ≠ 0 := by
    intro h
    have z : f = 0 := by rw [eq', h, zero_smul]
    exact id_nonzero (X x) (by simpa [z] using (IsSplitEpi.id f).symm)
  exact ⟨Units.mk0 d nz, eq'⟩

private def leftChannelTree (a : A) :=
  P.tensorCongr (L a) (Iso.refl m)

private def leftChannelRecoupled (a b : A) :=
  (P.assocIso (X a) m m).hom ≫ P.tensorMap (𝟙 (X a)) (squareProjection P X m sq b) ≫ (v a b).hom

private local instance leftEpi (a b : A) : IsSplitEpi (leftChannelRecoupled P X m v sq a b) := by
  unfold leftChannelRecoupled; infer_instance

/-- B(a,a*b), with child channel b and output channel a*b. -/
def leftChannelCoefficient (a b : A) : kˣ :=
  (squareRatio (k:=k) P X m sq labels (leftChannelTree P X m L a)
    (leftChannelRecoupled P X m v sq a b)).choose

theorem leftChannel_change {a b t : A} (ht : a*b=t) :
    (P.assocIso (X a) m m).hom ≫ P.tensorMap (𝟙 _) (squareProjection P X m sq b) ≫ (vertex P X v ht).hom =
      (leftChannelCoefficient (k:=k) P X m v L sq labels a b:k) •
      (P.tensorMap (L a).hom (𝟙 m) ≫ squareProjection P X m sq t) := by
  subst t
  simpa [vertex,leftChannelTree,leftChannelRecoupled,leftChannelCoefficient] using
    (squareRatio (k:=k) P X m sq labels (leftChannelTree P X m L a)
    (leftChannelRecoupled P X m v sq a b)).choose_spec

private def rightChannelTree (b : A) :=
  P.assocIso m m (X b) ≪≫ P.tensorCongr (Iso.refl m) (R b)

private def rightChannelFused (a b : A) :=
  P.tensorMap (squareProjection P X m sq a) (𝟙 (X b)) ≫ (v a b).hom

private local instance rightEpi (a b : A) : IsSplitEpi (rightChannelFused P X m v sq a b) := by
  unfold rightChannelFused; infer_instance

/-- E(b,a*b), with child channel a and output channel a*b. -/
def rightChannelCoefficient (a b : A) : kˣ :=
  (squareRatio (k:=k) P X m sq labels (rightChannelTree P X m R b)
    (rightChannelFused P X m v sq a b)).choose⁻¹

theorem rightChannel_change {a b t : A} (ht : a*b=t) :
    (P.assocIso m m (X b)).hom ≫ P.tensorMap (𝟙 _) (R b).hom ≫ squareProjection P X m sq t =
      (rightChannelCoefficient (k:=k) P X m v R sq labels a b:k) •
      (P.tensorMap (squareProjection P X m sq a) (𝟙 (X b)) ≫ (vertex P X v ht).hom) := by
  subst t
  have h := (squareRatio (k:=k) P X m sq labels (rightChannelTree P X m R b)
    (rightChannelFused P X m v sq a b)).choose_spec
  unfold rightChannelCoefficient
  rw [Units.val_inv_eq_inv_val]
  apply (eq_inv_smul_iff₀ (Units.ne_zero _)).mpr
  simpa [vertex,rightChannelTree,rightChannelFused] using h.symm

private def middleChannelTree (a : A) := P.tensorCongr (R a) (Iso.refl m)

private def middleChannelRecoupled (a x : A) :=
  (P.assocIso m (X a) m).hom ≫ P.tensorMap (𝟙 m) (L a).hom ≫ squareProjection P X m sq x

private local instance middleEpi (a x : A) : IsSplitEpi (middleChannelRecoupled P X m L sq a x) := by
  unfold middleChannelRecoupled; infer_instance

/-- The nonzero d(a,x) entry of the actual m,a,m associator at total x. -/
def middleChannelCoefficient (a x : A) : kˣ :=
  (squareRatio (k:=k) P X m sq labels (middleChannelTree P X m R a)
    (middleChannelRecoupled P X m L sq a x)).choose

omit [Group A] in
theorem middleChannel_change (a x : A) :
    (P.assocIso m (X a) m).hom ≫ P.tensorMap (𝟙 m) (L a).hom ≫ squareProjection P X m sq x =
      (middleChannelCoefficient (k:=k) P X m L R sq labels a x:k) •
      (P.tensorMap (R a).hom (𝟙 m) ≫ squareProjection P X m sq x) := by
  simpa [middleChannelTree,middleChannelRecoupled,middleChannelCoefficient] using
    (squareRatio (k:=k) P X m sq labels (middleChannelTree P X m R a)
    (middleChannelRecoupled P X m L sq a x)).choose_spec

omit [HasBiproduct X] [Group A] [IsAlgClosed k] [∀ a, FiniteDimensional k (X a ⟶ X a)] [HasKernels C] in
private theorem cancelChannel {Y : C} {a : A} (f : Y ⟶ X a) [IsSplitEpi f] {s t : kˣ}
    (h : (s:k) • f = (t:k) • f) : s=t := by
  apply Units.ext
  have hn : f ≠ 0 := by
    intro z
    exact id_nonzero (X a) (by simpa [z] using (IsSplitEpi.id f).symm)
  exact smul_left_injective k hn h

variable [Simple m] [FiniteDimensional k (m ⟶ m)]
local notation "p" => squareProjection P X m sq
local notation "B" => leftChannelCoefficient (k:=k) P X m v L sq labels
local notation "E" => rightChannelCoefficient (k:=k) P X m v R sq labels
local notation "ω" => coefficient (k:=k) P X v
local notation "u" => absorptionCoefficient (k:=k) P X v m L
local notation "w" => rightAbsorptionCoefficient (k:=k) P X v m R

include lin in
theorem pentagon_black_black_red_red (a b c : A) :
    B b c * B a (b*c) * u a b = ω a b c * B (a*b) c := by
  let ab := vertex P X v (show a*b=a*b from rfl)
  let bc := vertex P X v (show b*c=b*c from rfl)
  let t := vertex P X v (show a*(b*c)=a*(b*c) from rfl)
  let t' := vertex P X v (mul_assoc a b c)
  have h := contract_pentagon P lin ab.hom (L b).hom (p c) (L (a*b)).hom (L a).hom
    (p (b*c)) bc.hom (p (a*(b*c))) t.hom t'.hom
    (u a b) (B a (b*c)) (B b c) (B (a*b) c) (ω a b c)
    (absorption_change P X v m L _) (leftChannel_change P X m v L sq labels _)
    (leftChannel_change P X m v L sq labels _) (leftChannel_change P X m v L sq labels _)
    (fusion_change P X v _ _ _ _)
  exact cancelChannel X (s:=B b c * B a (b*c) * u a b) (t:=ω a b c * B (a*b) c)
    (P.tensorMap (P.tensorMap ab.hom (𝟙 _) ≫ (L (a*b)).hom) (𝟙 _) ≫ p _) h

include lin in
omit [Simple m] [FiniteDimensional k (m ⟶ m)] in
theorem pentagon_black_red_red_black (a b c : A) :
    E b c * ω a b c * B a b = B a (b*c) * E (a*b) c := by
  let ab := vertex P X v (show a*b=a*b from rfl)
  let bc := vertex P X v (show b*c=b*c from rfl)
  let t := vertex P X v (show a*(b*c)=a*(b*c) from rfl)
  let t' := vertex P X v (mul_assoc a b c)
  have h := contract_pentagon P lin (L a).hom (p b) (R c).hom (p (a*b)) ab.hom
    bc.hom (p (b*c)) t'.hom t.hom (p (a*(b*c)))
    (B a b) (ω a b c) (E b c) (E (a*b) c) (B a (b*c))
    (leftChannel_change P X m v L sq labels _) (fusion_change P X v _ _ _ _)
    (rightChannel_change P X m v R sq labels _) (rightChannel_change P X m v R sq labels _)
    (leftChannel_change P X m v L sq labels _)
  exact cancelChannel X (s:=E b c * ω a b c * B a b) (t:=B a (b*c) * E (a*b) c)
    (P.tensorMap (P.tensorMap (L a).hom (𝟙 _) ≫ p (a*b)) (𝟙 _) ≫ t'.hom) h

include lin in
theorem pentagon_red_red_black_black (a b c : A) :
    w b c * E (a*b) c * E a b = E a (b*c) * ω a b c := by
  let ab := vertex P X v (show a*b=a*b from rfl)
  let bc := vertex P X v (show b*c=b*c from rfl)
  let t := vertex P X v (show a*(b*c)=a*(b*c) from rfl)
  let t' := vertex P X v (mul_assoc a b c)
  have w_eq := rightAbsorption_change (k:=k) P X v m R b c
  have h := contract_pentagon P lin (p a) (R b).hom bc.hom ab.hom (p (a*b))
    (R c).hom (R (b*c)).hom t'.hom (p (a*(b*c))) t.hom
    (E a b) (E (a*b) c) (w b c) (ω a b c) (E a (b*c))
    (rightChannel_change P X m v R sq labels _) (rightChannel_change P X m v R sq labels _)
    (by simpa [bc,vertex] using w_eq)
    (fusion_change P X v _ _ _ _) (rightChannel_change P X m v R sq labels _)
  exact cancelChannel X (s:=w b c * E (a*b) c * E a b) (t:=E a (b*c) * ω a b c)
    (P.tensorMap (P.tensorMap (p a) (𝟙 _) ≫ ab.hom) (𝟙 _) ≫ t'.hom) h

/-- Rescale the actual projections by q(a) and their inclusions by q(a)⁻¹. -/
def scaledSquare (q : A → kˣ) := sq ≪≫ biproduct.mapIso (fun a => PivotalTrace.scaledIso (q a) (Iso.refl (X a)))

omit [Group A] [HasKernels C] [IsAlgClosed k] [Simple m] [FiniteDimensional k (m ⟶ m)]
    [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)] in
theorem scaledSquare_projection (q : A → kˣ) (a : A) :
    squareProjection P X m (scaledSquare P X m sq q) a = (q a:k) • p a := by
  simp [scaledSquare, squareProjection, PivotalTrace.scaledIso]

include lin in
/-- In a gauge with ω=u=1, the paper's rescaling h(a)=B(a,a) kills B. -/
theorem leftChannel_scaledSquare
    (ho : ∀ a b c, ω a b c = 1) (hu : ∀ a b, u a b = 1) (a b : A) :
    leftChannelCoefficient (k:=k) P X m v L (scaledSquare P X m sq (fun c => B c 1)) labels a b = 1 := by
  let q (c : A) := B c 1
  let sq' := scaledSquare P X m sq q
  let d := leftChannelCoefficient (k:=k) P X m v L sq' labels a b
  have hq : q b * B a b = q (a*b) := by
    simpa only [mul_one, ho, hu, one_mul, q] using pentagon_black_black_red_red P X m v L sq labels lin a b 1
  have old := leftChannel_change (k:=k) P X m v L sq labels (a:=a) (b:=b) rfl
  have new := leftChannel_change (k:=k) P X m v L sq' labels (a:=a) (b:=b) rfl
  let f := P.tensorMap (L a).hom (𝟙 m) ≫ p (a*b)
  change _ = (d:k) • _ at new
  simp only [sq',scaledSquare_projection,lin.right, Linear.smul_comp, Linear.comp_smul, old,
    smul_smul] at new
  have e := cancelChannel X f (s:=q b * B a b) (t:=d * q (a*b)) new
  apply mul_right_cancel (b:=q (a*b))
  simpa only [one_mul, hq, d, sq', q] using e.symm

include lin L in
omit [Simple m] [FiniteDimensional k (m ⟶ m)] in
/-- Once B is one, E(c,bc) depends only on c. -/
theorem rightChannel_constant (ho : ∀ a b c, ω a b c = 1) (hB : ∀ a b, B a b = 1) (a b : A) :
    E a b = E 1 b := by
  simpa only [ho, hB, one_mul, mul_one] using
    (pentagon_black_red_red_black P X m v L R sq labels lin a 1 b).symm

/-- Rescale the actual m,b projection by the inverse of E(b,b). -/
def normalRightAbsorption (b : A) :=
  PivotalTrace.scaledIso (E 1 b)⁻¹ (R b)

include lin L in
omit [Simple m] [FiniteDimensional k (m ⟶ m)] in
theorem rightChannel_normalRightAbsorption (ho : ∀ a b c, ω a b c = 1) (hB : ∀ a b, B a b = 1)
    (a b : A) :
    rightChannelCoefficient (k:=k) P X m v (normalRightAbsorption (k:=k) P X m v R sq labels) sq labels a b = 1 := by
  let R' := normalRightAbsorption (k:=k) P X m v R sq labels
  let d := rightChannelCoefficient (k:=k) P X m v R' sq labels a b
  let f := P.tensorMap (p a) (𝟙 (X b)) ≫ (vertex P X v (show a*b=a*b from rfl)).hom
  have h := rightChannel_change (k:=k) P X m v R' sq labels (a:=a) (b:=b) rfl
  have old := rightChannel_change (k:=k) P X m v R sq labels (a:=a) (b:=b) rfl
  have c := rightChannel_constant P X m v L R sq labels lin ho hB a b
  change _ = (d:k) • f at h
  simp only [R', normalRightAbsorption, PivotalTrace.scaledIso, lin.right, Linear.smul_comp,
    Linear.comp_smul, old, smul_smul, c, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _)] at h
  exact (cancelChannel X f (s:=1) (t:=d) h).symm

include lin v sq R in
/-- The full normal gauge (4B.5) on the actual binary morphisms. The black
fusion, red splitting and right absorption are rescaled in the order of the
paper; the left absorption remains the specified morphism. -/
theorem exists_normalVertices :
    ∃ (v' : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) (sq' : P.tensor m m ≅ ⨁ X)
      (R' : ∀ a, P.tensor m (X a) ≅ m),
      (∀ a b c, coefficient (k:=k) P X v' a b c = 1) ∧
      (∀ a b, absorptionCoefficient (k:=k) P X v' m L a b = 1) ∧
      (∀ a b, rightAbsorptionCoefficient (k:=k) P X v' m R' a b = 1) ∧
      (∀ a b, leftChannelCoefficient (k:=k) P X m v' L sq' labels a b = 1) ∧
      (∀ a b, rightChannelCoefficient (k:=k) P X m v' R' sq' labels a b = 1) := by
  let v' := absorptionNormalizedVertices (k:=k) P X v m L
  let q := fun c => leftChannelCoefficient (k:=k) P X m v' L sq labels c 1
  let sq' := scaledSquare P X m sq q
  let R' := normalRightAbsorption (k:=k) P X m v' R sq' labels
  have ho := coefficient_absorptionNormalizedVertices P X v m L lin
  have hu := absorptionCoefficient_normalized P X v m L lin
  have hB := leftChannel_scaledSquare P X m v' L sq labels lin ho hu
  have hE := rightChannel_normalRightAbsorption P X m v' L R sq' labels lin ho hB
  refine ⟨v', sq', R', ho, hu, ?_, hB, hE⟩
  intro a b
  have h := pentagon_red_red_black_black P X m v' R' sq' labels lin 1 a b
  rw [show rightChannelCoefficient (k:=k) P X m v' R' sq' labels (1*a) b = 1 from hE _ _,
    show rightChannelCoefficient (k:=k) P X m v' R' sq' labels 1 a = 1 from hE _ _,
    show rightChannelCoefficient (k:=k) P X m v' R' sq' labels 1 (a*b) = 1 from hE _ _,
    show coefficient (k:=k) P X v' 1 a b = 1 from ho _ _ _] at h
  simpa only [mul_one] using h

end
end TYSemigroups.BlackAssociator
