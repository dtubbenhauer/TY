import TYSemigroups.TargetMonoidal
import TYSemigroups.WholeGroupIdeal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! Tensor-compatible natural automorphisms of the identity on TY channel
families. Naturality against all columns determines every component, including
components on objects with repeated simple summands. -/

open CategoryTheory MonoidalCategory

namespace TYSemigroups.Diagram.PivotalCharacters

universe u
variable {L : Type u} {k : Type*} [Field k]
abbrev Families (L : Type u) (k : Type*) [Field k] := ChannelFamily.{u} L k
local notation "C" => Families L k

/-- Multiplication by a specified scalar at each simple root. -/
def diagonal (p : L → k) (X : C) : X ⟶ X := fun t => p t • LinearMap.id

/-- A test object with one copy in every degree. -/
def regularFamily (L : Type u) (k : Type*) [Field k] : ChannelFamily.{u} L k :=
  ⟨fun _ => PUnit⟩

/-- Read the scalar of a natural endomorphism at a specified root. -/
def rootScalar (g : 𝟭 C ⟶ 𝟭 C) (t : L) : k :=
  g.app (regularFamily L k) t (fun _ => 1) .unit

/-- Naturality against a column with values in X recovers every component. -/
theorem app_eq_diagonal (g : 𝟭 C ⟶ 𝟭 C) (X : C) :
    g.app X = diagonal (rootScalar g) X := by
  classical
  funext t
  apply LinearMap.ext
  intro v
  let w : ∀ z, X.index z → k := Function.update (fun _ _ => 0) t v
  have ht : w t = v := by simp [w]
  let col : regularFamily L k ⟶ X := fun z =>
    (LinearMap.proj PUnit.unit).smulRight (w z)
  have H := congrArg (fun f : regularFamily L k ⟶ X => f t (fun _ => (1:k))) (g.naturality col)
  change g.app X t ((1:k) • w t) = rootScalar g t • w t at H
  simpa [ht] using H

/-- The natural isomorphism scaling each root by an invertible scalar. -/
def rootIso (p : L → kˣ) : 𝟭 C ≅ 𝟭 C where
  hom := {
    app := diagonal (fun r => (p r : k))
    naturality := by
      intro X Y f
      funext r
      ext v i
      change _ * (f r v i) = f r ((_ : k) • v) i
      rw [map_smul]
      rfl }
  inv := {
    app := diagonal (fun r => ((p r)⁻¹ : kˣ))
    naturality := by
      intro X Y f
      funext r
      ext v i
      change _ * (f r v i) = f r ((_ : k) • v) i
      rw [map_smul]
      rfl }
  hom_inv_id := by
    ext X : 2
    funext r
    ext v i
    change (((p r)⁻¹ : kˣ) : k) * ((p r : k) * v i) = v i
    simp [← mul_assoc]
  inv_hom_id := by
    ext X : 2
    funext r
    ext v i
    change (p r : k) * ((((p r)⁻¹ : kˣ) : k) * v i) = v i
    simp [← mul_assoc]

@[simp] theorem rootScalar_rootIso (p : L → kˣ) (t : L) :
    rootScalar (rootIso p).hom t = p t := by
  change (p t : k) * 1 = (p t : k)
  simp

def rootUnit (g : 𝟭 C ≅ 𝟭 C) (t : L) : kˣ where
  val := rootScalar g.hom t
  inv := rootScalar g.inv t
  val_inv := by
    have h := congrArg (fun f : regularFamily L k ⟶ regularFamily L k => f t (fun _ => (1:k)) .unit)
      (g.inv_hom_id_app (regularFamily L k))
    rw [app_eq_diagonal g.hom, app_eq_diagonal g.inv] at h
    change rootScalar g.hom t * (rootScalar g.inv t * 1) = 1 at h
    simpa using h
  inv_val := by
    have h := congrArg (fun f : regularFamily L k ⟶ regularFamily L k => f t (fun _ => (1:k)) .unit)
      (g.hom_inv_id_app (regularFamily L k))
    rw [app_eq_diagonal g.hom, app_eq_diagonal g.inv] at h
    change rootScalar g.inv t * (rootScalar g.hom t * 1) = 1 at h
    simpa using h

theorem rootIso_rootUnit (g : 𝟭 C ≅ 𝟭 C) : rootIso (rootUnit g) = g := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact (app_eq_diagonal g.hom X).symm

variable {A : Type u} [CommGroup A] [Fintype A]
local notation "J" => GroupIdeal.whole A
local notation "F" => Families (Option A) k

private noncomputable abbrev coords (B : Type*) [Fintype B] := Finsupp.linearEquivFunOnFinite k k B

private theorem coords_basis {B : Type*} [Fintype B] (b : B) :
    coords (k := k) B (Finsupp.single b 1) = Pi.basisFun k B b := by
  classical
  rw [coords, Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]

private theorem diagonal_tensor_basis (p q : Option A → k) (X Y : F) (t : Option A)
    (c : FusionCopies J X.index Y.index t) :
    familyTensorMap J (diagonal p X) (diagonal q Y) t (Pi.basisFun k _ c) =
      (p c.leftRoot * q c.rightRoot) • Pi.basisFun k _ c := by
  classical
  change coords _ (tensorCopiesMap J _ _ t ((coords _).symm (Pi.basisFun k _ c))) = _
  rw [← coords_basis, LinearEquiv.symm_apply_apply, tensorCopiesMap,
    Finsupp.linearCombination_single, one_smul]
  change coords _ (fusionVector J c.allowed
    (p c.leftRoot • Pi.basisFun k _ c.leftTree) (q c.rightRoot • Pi.basisFun k _ c.rightTree)) = _
  simp only [map_smul, LinearMap.smul_apply, fusionVector_basis, smul_smul]
  rw [mul_comm]

/-- Unit and tensor coherence for a natural automorphism of the identity. -/
abbrev MonoidalAut (K : Type*) [Category K] [MonoidalCategory K] :=
  {g : 𝟭 K ≅ 𝟭 K // NatTrans.IsMonoidal g.hom}

variable (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

noncomputable abbrev FamilyAut :=
  letI := familyMonoidalCategory J χ hτ
  MonoidalAut F

def colour (ρ : kˣ) : Option A → kˣ
  | none => ρ
  | some _ => 1

private theorem colour_allowed (ρ : kˣ) (hsq : ρ ^ 2 = 1) {x y t : Option A}
    (h : t ∈ outputs J x y) : colour ρ t = colour ρ x * colour ρ y := by
  classical
  cases x <;> cases y <;> cases t <;>
    simp_all [outputs, FusionRules.simple, colour, GroupIdeal.whole, pow_two]

/-- The sign automorphism on the entire graded additive category. -/
noncomputable def signAut (ρ : {ρ : kˣ // ρ^2 = 1}) : FamilyAut χ hτ := by
  letI := familyMonoidalCategory J χ hτ
  refine ⟨rootIso (colour ρ.val), ⟨?_, ?_⟩⟩
  · simp only [Functor.LaxMonoidal.id_ε, Category.id_comp]
    funext t
    apply LinearMap.ext
    intro v
    funext i
    obtain ⟨⟨hi⟩⟩ := i
    subst t
    change (1 : k) * _ = _
    rw [one_mul]
    rfl
  · intro X Y
    simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id]
    funext t
    apply (Pi.basisFun k _).ext
    intro c
    change (colour ρ.val t : k) • Pi.basisFun k _ c =
      familyTensorMap J (diagonal _ X) (diagonal _ Y) t (Pi.basisFun k _ c)
    rw [diagonal_tensor_basis, colour_allowed ρ.val ρ.property c.allowed]
    rfl

/-- The scalar of any monoidal natural isomorphism multiplies along every
admissible binary channel. -/
theorem rootUnit_allowed (g : FamilyAut χ hτ) {x y t : Option A} (h : t ∈ outputs J x y) :
    rootUnit g.val t = rootUnit g.val x * rootUnit g.val y := by
  letI := familyMonoidalCategory J χ hτ
  let R := regularFamily (Option A) k
  have H := g.property.tensor R R
  simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id] at H
  change g.val.hom.app (familyTensor J R R) = familyTensorMap J (g.val.hom.app R) (g.val.hom.app R) at H
  rw [app_eq_diagonal g.val.hom, app_eq_diagonal g.val.hom R] at H
  let c : FusionCopies J R.index R.index t := ⟨x, y, .unit, .unit, h⟩
  have H' := congrArg (fun f : familyTensor J R R ⟶ familyTensor J R R => f t (Pi.basisFun k _ c) c) H
  change (rootScalar g.val.hom t * Pi.basisFun k _ c c) =
    familyTensorMap J _ _ t (Pi.basisFun k _ c) c at H'
  rw [diagonal_tensor_basis] at H'
  apply Units.ext
  classical
  simpa [rootUnit, c, Pi.basisFun_apply, Pi.single_apply] using H'

/-- Absorption of a black label into red forces its scalar to be one. -/
theorem rootUnit_black (g : FamilyAut χ hτ) (a : A) : rootUnit g.val (some a) = 1 := by
  have h := rootUnit_allowed χ hτ g (x := some a) (y := none) (t := none)
    (by classical simp [outputs, FusionRules.simple])
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

/-- Red times red has a black unit summand. -/
theorem rootUnit_red_sq (g : FamilyAut χ hτ) : rootUnit g.val none ^ 2 = 1 := by
  have h := rootUnit_allowed χ hτ g (x := none) (y := none) (t := some 1)
    (by classical simp [outputs, FusionRules.simple, GroupIdeal.whole])
  rw [pow_two, ← h, rootUnit_black]

/-- All tensor-compatible natural automorphisms on graded families, classified
by the scalar of the red strand. -/
noncomputable def familyCharacterEquiv : FamilyAut χ hτ ≃ {ρ : kˣ // ρ^2 = 1} where
  toFun g := ⟨rootUnit g.val none, rootUnit_red_sq χ hτ g⟩
  invFun := signAut χ hτ
  left_inv g := by
    apply Subtype.ext
    change rootIso _ = g.val
    rw [← rootIso_rootUnit g.val]
    congr 1
    funext t
    cases t with
    | none => rfl
    | some a => exact (rootUnit_black χ hτ g a).symm
  right_inv ρ := by
    apply Subtype.ext
    apply Units.ext
    exact rootScalar_rootIso (colour ρ.val) (none : Option A)

end TYSemigroups.Diagram.PivotalCharacters
