import TYSemigroups.BlackAssociatorExtraction
import TYSemigroups.BlackGaugeCohomology
import TYSemigroups.SemigroupalBraiding

/-! # Absorption trivializes the black associator (Lemma 4B.3)

Use the actual pentagon on the four objects a,b,c,m. Only the black binary
multiplication and the left absorption of a simple m are required here. The
argument works even for a semigroup without an identity. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.BlackAssociator
noncomputable section
variable {S k C : Type*} [Semigroup S] [Field k] [Category C] [Preadditive C] [Linear k C]
variable (P : Semigroupal C) (X : S → C)
    (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))
    (m : C) (z : ∀ a, P.tensor (X a) m ≅ m)

private def leftAbsTree (a b : S) : P.tensor (P.tensor (X a) (X b)) m ≅ m :=
  P.tensorCongr (v a b) (Iso.refl m) ≪≫ z (a*b)

private def rightAbsTree (a b : S) : P.tensor (P.tensor (X a) (X b)) m ≅ m :=
  P.assocIso _ _ m ≪≫ P.tensorCongr (Iso.refl _) (z b) ≪≫ z a

variable [IsAlgClosed k] [HasKernels C] [Simple m] [FiniteDimensional k (m ⟶ m)]

private theorem absorption_exists (a b : S) :
    ∃ d : kˣ, (rightAbsTree P X m z a b).hom = (d : k) • (leftAbsTree P X v m z a b).hom := by
  let L := leftAbsTree P X v m z a b
  let R := rightAbsTree P X m z a b
  obtain ⟨d,hd⟩ := endomorphism_simple_eq_smul_id k (L.inv ≫ R.hom)
  have nz : d ≠ 0 := by
    intro h
    exact (isIso_iff_nonzero (L.inv ≫ R.hom)).mp (by infer_instance) (by simpa [h] using hd.symm)
  refine ⟨Units.mk0 d nz, ?_⟩
  simpa [L,R] using (congrArg (fun f => L.hom ≫ f) hd).symm

/-- The coefficient u(a,b) of the actual a,b,m recoupling. -/
def absorptionCoefficient (a b : S) : kˣ := (absorption_exists P X v m z a b (k:=k)).choose

theorem absorption_change {a b t : S} (h : a*b = t) :
    (P.assocIso (X a) (X b) m).hom ≫ P.tensorMap (𝟙 _) (z b).hom ≫ (z a).hom =
      (absorptionCoefficient (k:=k) P X v m z a b : k) •
        (P.tensorMap (vertex P X v h).hom (𝟙 m) ≫ (z t).hom) := by
  subst t
  simpa [vertex, rightAbsTree, leftAbsTree] using (absorption_exists P X v m z a b (k:=k)).choose_spec

variable [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
variable (lin : TensorScalars P k)

include lin in
/-- The actual four-object pentagon gives the abcm component of (4B.2)
before any change of gauge. -/
theorem pentagon_black_black_black_red (a b c : S) :
    let ω := coefficient (k:=k) P X v
    let u := absorptionCoefficient (k:=k) P X v m z
    ω a b c * u a (b*c) * u b c = u (a*b) c * u a b := by
  let ω := coefficient (k:=k) P X v
  let u := absorptionCoefficient (k:=k) P X v m z
  let p := vertex P X v (show a*b=a*b from rfl)
  let q := vertex P X v (show b*c=b*c from rfl)
  let l := vertex P X v (mul_assoc a b c)
  let l' := vertex P X v (show a*(b*c)=a*(b*c) from rfl)
  have h := contract_pentagon P lin p.hom q.hom (z c).hom l.hom l'.hom
    (z (b*c)).hom (z b).hom (z (a*(b*c))).hom (z a).hom (z (a*b)).hom
    (ω a b c) (u a (b*c)) (u b c) (u (a*b) c) (u a b)
    (fusion_change P X v _ _ _ _) (absorption_change P X v m z _) (absorption_change P X v m z _)
    (absorption_change P X v m z _) (absorption_change P X v m z _)
  let T := P.tensorCongr (P.tensorCongr p (Iso.refl _) ≪≫ l) (Iso.refl m) ≪≫ z (a*(b*c))
  have hn : T.hom ≠ 0 := by
    intro hz
    exact id_nonzero m (by simpa only [hz, comp_zero] using T.inv_hom_id.symm)
  have scal := smul_left_injective k hn h
  apply Units.ext
  simpa only [Units.val_mul, mul_comm, mul_left_comm, mul_assoc, u, ω] using scal

include lin in
/-- The extracted black associator is the coboundary of the inverse
absorption coefficient. This proves triviality for the original category. -/
theorem coefficient_eq_absorption_coboundary :
    coefficient (k:=k) P X v =
      BlackCocycle.coboundary (fun a b => (absorptionCoefficient (k:=k) P X v m z a b)⁻¹) := by
  funext a b c
  have h := congrArg Additive.ofMul (pentagon_black_black_black_red P X v m z lin a b c)
  apply Additive.ofMul.injective
  simp only [BlackCocycle.coboundary, ofMul_mul, ofMul_div, ofMul_inv] at h ⊢
  linear_combination (norm := abel) h

include z in
theorem blackClass_eq_one :
    BlackCocycle.classOf S kˣ ⟨coefficient P X v, coefficient_isCocycle P X v lin⟩ = 1 := by
  rw [← map_one (BlackCocycle.classOf S kˣ)]
  symm
  apply (BlackCocycle.classOf_eq_iff _ _).mpr
  refine ⟨fun a b => (absorptionCoefficient (k:=k) P X v m z a b)⁻¹, fun a b c => ?_⟩
  change coefficient P X v a b c = 1 * _
  rw [one_mul, coefficient_eq_absorption_coboundary P X v m z lin]

/-- The actual multiplication maps in the black gauge of Lemma 4B.3.
Their splitting maps are rescaled by the reciprocal. -/
def absorptionNormalizedVertices := scaledVertices P X v (absorptionCoefficient (k:=k) P X v m z)

include lin in
omit [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)] in
theorem absorptionCoefficient_normalized (a b : S) :
    absorptionCoefficient (k:=k) P X (absorptionNormalizedVertices (k:=k) P X v m z) m z a b = 1 := by
  let w := absorptionNormalizedVertices (k:=k) P X v m z
  let L := leftAbsTree P X v m z a b
  let L' := leftAbsTree P X w m z a b
  have h := (absorption_exists P X v m z a b (k:=k)).choose_spec
  have h' := (absorption_exists P X w m z a b (k:=k)).choose_spec
  change (rightAbsTree P X m z a b).hom = (absorptionCoefficient (k:=k) P X v m z a b : k) • L.hom at h
  change (rightAbsTree P X m z a b).hom = (absorptionCoefficient (k:=k) P X w m z a b : k) • L'.hom at h'
  have eqL : L'.hom = (absorptionCoefficient (k:=k) P X v m z a b : k) • L.hom := by
    change P.tensorMap (_ • _) _ ≫ _ = _ • (P.tensorMap _ _ ≫ _)
    rw [lin.left, Linear.smul_comp]
  rw [← eqL] at h
  have hn : L'.hom ≠ 0 := by
    intro hz
    exact id_nonzero m (by simpa only [hz, comp_zero] using L'.inv_hom_id.symm)
  apply Units.ext
  change (absorptionCoefficient (k:=k) P X w m z a b : k) = 1
  apply smul_left_injective k hn
  dsimp only
  rw [← h', one_smul, h]

include lin in
theorem coefficient_absorptionNormalizedVertices (a b c : S) :
    coefficient (k:=k) P X (absorptionNormalizedVertices (k:=k) P X v m z) a b c = 1 := by
  rw [coefficient_eq_absorption_coboundary P X _ m z lin]
  simp [BlackCocycle.coboundary, absorptionCoefficient_normalized P X v m z lin]

end
end TYSemigroups.BlackAssociator
