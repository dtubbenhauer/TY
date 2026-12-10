import TYSemigroups.BalanceTransport
import TYSemigroups.BalancingScalars
import TYSemigroups.PivotalCharacters
import TYSemigroups.BraidingNormalForm

/-! Proposition 8D.2 for the finite additive category of nonempty diagram
words. Read all components of a natural automorphism from its scalar at
each root, then test (8D.1) on the columns of the actual fusion tensor. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding
open PivotalCharacters
universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
private abbrev BalanceFamilies (S : Type u) (k : Type*) [Field k] := ChannelFamily.{u} (Option S) k
local notation "Fam" => BalanceFamilies S k
local notation "T" => channelSemigroupal I χ H
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D
local notation "E" => treeBasisSemigroupalEquivalence I χ H

private noncomputable abbrev coords (B : Type*) [Fintype B] := Finsupp.linearEquivFunOnFinite k k B

private theorem coords_basis {B : Type*} [Fintype B] (b : B) :
    coords (k := k) B (Finsupp.single b 1) = Pi.basisFun k B b := by
  classical
  rw [coords, Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]

/-- Tensoring two root-diagonal maps multiplies the two child weights on each vertex. -/
theorem diagonal_tensor_column (f g : Option S → k) (X Y : Fam) {t : Option S}
    (d : FusionCopies I X.index Y.index t) :
    familyTensorMap I (diagonal f X) (diagonal g Y) t (Pi.basisFun k _ d) =
      (f d.leftRoot * g d.rightRoot) • Pi.basisFun k _ d := by
  classical
  change coords _ (tensorCopiesMap I _ _ t ((coords _).symm (Pi.basisFun k _ d))) = _
  rw [← coords_basis, LinearEquiv.symm_apply_apply, tensorCopiesMap,
    Finsupp.linearCombination_single, one_smul]
  change coords _ (fusionVector I d.allowed
    (f d.leftRoot • Pi.basisFun k _ d.leftTree) (g d.rightRoot • Pi.basisFun k _ d.rightTree)) = _
  simp only [map_smul, LinearMap.smul_apply, fusionVector_basis, smul_smul]
  rw [mul_comm]

private theorem normal_column (c : (T).Braiding) {X Y : Fam} {t : Option S}
    (d : FusionCopies I X.index Y.index t) :
    (c.app X Y).hom t (Pi.basisFun k _ d) =
      ((normalCoefficients I χ (channelParameters I χ H c)).value I d.leftRoot d.rightRoot t : k) •
        Pi.basisFun k _ (swapCopy I (commutative_of_crossing I c.toCrossing) d) := by
  have h : crossingWeights I c.toCrossing =
      (normalCoefficients I χ (channelParameters I χ H c)).weights I := by
    rw [← channel_coefficients I χ H c]
    exact ((Coefficients.weightsEquiv I).apply_symm_apply _).symm
  rw [crossing_column I c.toCrossing d, h]
  rfl

private theorem double_cross_column (c : (T).Braiding) (w : Option S → kˣ)
    {X Y : Fam} {t : Option S} (d : FusionCopies I X.index Y.index t) :
    let v := (normalCoefficients I χ (channelParameters I χ H c)).value I
    (c.app Y X).hom t ((c.app X Y).hom t (familyTensorMap I
      (diagonal (fun a => (w a : k)) X) (diagonal (fun a => (w a : k)) Y) t (Pi.basisFun k _ d))) =
      ((w d.leftRoot : k) * (w d.rightRoot : k) * (v d.leftRoot d.rightRoot t : k) *
        (v d.rightRoot d.leftRoot t : k)) • Pi.basisFun k _ d := by
  dsimp only
  erw [diagonal_tensor_column, map_smul, normal_column I χ H c d, map_smul, map_smul,
    normal_column I χ H c (swapCopy I _ d)]
  simp only [smul_smul, mul_assoc]
  rfl

/-- The balancing law at all finite families is equivalent to its scalar row
on every named fusion channel, also when child multiplicities exceed one. -/
theorem rootIso_isBalancing_iff (c : (T).Braiding) (w : Option S → kˣ) :
    Semigroupal.IsBalancing c (rootIso w) ↔ BalancingRows I χ (channelParameters I χ H c) w := by
  classical
  constructor
  · intro h x y t
    let R := regularFamily (Option S) k
    let d : FusionCopies I R.index R.index t.val := ⟨x,y,.unit,.unit,t.property⟩
    have col := congrArg (fun f : familyTensor I R R ⟶ familyTensor I R R =>
      f t.val (Pi.basisFun k _ d)) (h R R)
    change (w t.val : k) • Pi.basisFun k _ d = _ at col
    have e := col.trans (double_cross_column I χ H c w d)
    apply Units.ext
    simpa [Units.val_mul, Pi.basisFun_apply, Pi.single_apply, d] using congrFun e d
  · intro h X Y
    funext t
    apply (Pi.basisFun k _).ext
    intro d
    change (w t : k) • Pi.basisFun k _ d = _
    erw [double_cross_column I χ H c w d]
    rw [h d.leftRoot d.rightRoot ⟨t,d.allowed⟩]
    rfl

/-- All balancings on the channel category, including their values at arbitrary finite sums. -/
noncomputable def channelBalanceEquiv (c : (T).Braiding) :
    Semigroupal.Balance c ≃ Pivotal.Sign k :=
  let u : Semigroupal.Balance c ≃ {w // BalancingRows I χ (channelParameters I χ H c) w} := {
    toFun := fun θ => ⟨rootUnit θ.val, (rootIso_isBalancing_iff I χ H c _).mp
      (by rw [rootIso_rootUnit]; exact θ.property)⟩
    invFun := fun w => ⟨rootIso w.val, (rootIso_isBalancing_iff I χ H c _).mpr w.property⟩
    left_inv := fun θ => Subtype.ext (rootIso_rootUnit θ.val)
    right_inv := fun w => Subtype.ext (funext fun t => Units.ext (rootScalar_rootIso w.val t)) }
  u.trans (balancingRowsEquiv I χ _ (channel_exponent_two I χ H c))

/-- Classification for the actual diagrams; the argument c is any ambient braiding. -/
noncomputable def diagramBalanceEquiv (c : (P).Braiding) :
    Semigroupal.Balance c ≃ Pivotal.Sign k :=
  ((E).backward.balanceEquiv c).trans (channelBalanceEquiv I χ H ((E).braidingEquiv.symm c))

/-- The constructed balancing on any diagram sum is diagonal on its evaluated
root blocks, including repeated copies and empty direct sums. -/
theorem diagramBalanceEquiv_symm_app (c : (P).Braiding) (ρ : Pivotal.Sign k) (X : DiagramSum D) :
    (additiveEvaluation I χ τ H).map (((diagramBalanceEquiv I χ H c).symm ρ).val.hom.app X) =
      diagonal (fun t => (balanceWeight I χ (parametersOfDiagram I χ H c) ρ t : k))
        ((additiveEvaluation I χ τ H).obj X) :=
  (E).backward.backward.map_pullIdentityAut_app
    (rootIso (balanceWeight I χ (parametersOfDiagram I χ H c) ρ)) X

/-- The actual singleton strand used to read a component in (8D.2). -/
abbrev balanceStrand (t : Option S) : DiagramSum D :=
  (Mat_.embedding (Object D)).obj ⟨.one t⟩

/-- Evaluate the component on an ambient simple, and use full faithfulness
to recover that scalar times its identity in the diagram category. -/
theorem diagramBalanceEquiv_symm_simple (c : (P).Braiding) (ρ : Pivotal.Sign k) (t : Option S) :
    ((diagramBalanceEquiv I χ H c).symm ρ).val.hom.app (balanceStrand I χ (τ := τ) t) =
      (balanceWeight I χ (parametersOfDiagram I χ H c) ρ t : k) • 𝟙 _ := by
  let w := balanceWeight I χ (parametersOfDiagram I χ H c) ρ
  let i := (additiveEvaluation_embedding I χ τ H).app (Object.mk (R := D) (.one t))
  apply (additiveEvaluation I χ τ H).map_injective
  rw [diagramBalanceEquiv_symm_app, Functor.map_smul]
  change _ = (w t : k) • (additiveEvaluation I χ τ H).map (𝟙 _)
  rw [(additiveEvaluation I χ τ H).map_id]
  let g := rootIso w
  have eq := g.hom.naturality i.hom
  have root : g.hom.app ((fixedBlockFunctor I χ τ H).obj ⟨.one t⟩) = (w t : k) • 𝟙 _ := by
    funext r
    apply LinearMap.ext
    intro v
    funext u
    change FusionProjection I (.of t) r at u
    cases u
    rfl
  apply (cancel_mono i.hom).mp
  change g.hom.app _ ≫ i.hom = _
  simp only [Functor.id_map] at eq
  refine eq.symm.trans ?_
  rw [root]
  simp

/-- Read the simple components starting from any balancing on the ambient diagrams. -/
theorem diagramBalanceEquiv_simple (c : (P).Braiding) (θ : Semigroupal.Balance c) (t : Option S) :
    θ.val.hom.app (balanceStrand I χ (τ := τ) t) =
      (balanceWeight I χ (parametersOfDiagram I χ H c) (diagramBalanceEquiv I χ H c θ) t : k) • 𝟙 _ := by
  simpa using diagramBalanceEquiv_symm_simple I χ H c (diagramBalanceEquiv I χ H c θ) t

include H in
/-- The black twist is fixed by the ambient label's ideal image. -/
theorem balance_black (c : (P).Braiding) (θ : Semigroupal.Balance c) (s : S) :
    θ.val.hom.app (balanceStrand I χ (τ := τ) (some s)) =
      χ.value (I.retraction s) (I.retraction s) • 𝟙 _ :=
  diagramBalanceEquiv_simple I χ H c θ (some s)

include H in
/-- The twist on the group-ideal identity strand, including a proper ideal
in a semigroup with no global identity. -/
theorem balance_local_unit (c : (P).Braiding) (θ : Semigroupal.Balance c) :
    θ.val.hom.app (balanceStrand I χ (τ := τ) (some (I.incl 1))) = 𝟙 _ := by
  rw [balance_black I χ H, I.retraction_incl, χ.value_one_left, one_smul]

/-- The red scalar is the pivotal sign divided by the positive unit-channel
crossing. This formula reads the sign from an arbitrary balancing. -/
theorem balance_red (c : (P).Braiding) (θ : Semigroupal.Balance c) :
    θ.val.hom.app (balanceStrand I χ (τ := τ) none) =
      (((diagramBalanceEquiv I χ H c θ).val : k) / ((parametersOfDiagram I χ H c).β : k)) • 𝟙 _ := by
  simpa only [balanceWeight_red, Units.val_div_eq_div_val] using diagramBalanceEquiv_simple I χ H c θ none

include H in
theorem card_diagramBalance (c : (P).Braiding) :
    Nat.card (Semigroupal.Balance c) = if ringChar k = 2 then 1 else 2 :=
  (Nat.card_congr (diagramBalanceEquiv I χ H c)).trans (Pivotal.card_sign k)

include H in
/-- At a nontrivial group ideal a fixed ambient braiding admits precisely two balancings. -/
theorem card_diagramBalance_nontrivial (c : (P).Braiding) (hN : 1 < Fintype.card A) :
    Nat.card (Semigroupal.Balance c) = 2 := by
  let p := parametersOfDiagram I χ H c
  let ha := exponent_two_of_braiding I χ H c
  exact (Nat.card_congr ((diagramBalanceEquiv I χ H c).trans
    (balancingRowsEquiv I χ p ha).symm)).trans (card_balancingRows_nontrivial I χ p ha hN)

include H in
/-- In characteristic two the sole balancing acts by the identity on every
finite sum of diagram words. The ideal has exactly one label. -/
theorem diagramBalance_char_two (c : (P).Braiding) (hc : ringChar k = 2) :
    (∀ a : A, a=1) ∧ Nat.card (Semigroupal.Balance c) = 1 ∧
      ∀ (θ : Semigroupal.Balance c) (X : DiagramSum D), θ.val.hom.app X = 𝟙 X := by
  let p := parametersOfDiagram I χ H c
  let ha := exponent_two_of_braiding I χ H c
  refine ⟨χ.trivial_of_char_two ha hc, by rw [card_diagramBalance I χ H c, if_pos hc], ?_⟩
  intro θ X
  let ρ := diagramBalanceEquiv I χ H c θ
  have one := ((balanceWeight_rows I χ p ha ρ).all_one_of_char_two I χ p ha hc H).2.2
  have app := diagramBalanceEquiv_symm_app I χ H c (diagramBalanceEquiv I χ H c θ) X
  rw [Equiv.symm_apply_apply] at app
  apply (additiveEvaluation I χ τ H).map_injective
  rw [app]
  change _ = (additiveEvaluation I χ τ H).map (𝟙 X)
  rw [(additiveEvaluation I χ τ H).map_id X]
  funext t
  change (balanceWeight I χ p ρ t : k) • LinearMap.id = _
  rw [one, Units.val_one, one_smul]
  rfl

/-- The red component (8D.3) with the sign selected by positive dimensions
over the complex numbers. -/
theorem positiveBalance_red (ψ : TYBicharacter A ℂ) {t : ℂ} (h : (Fintype.card A : ℂ)*t^2=1)
    (c : (additiveSemigroupal (globalRelations I ψ t)).Braiding) :
    ((diagramBalanceEquiv I ψ h c).symm (Pivotal.positiveSign h)).val.hom.app
        (balanceStrand I ψ (τ := t) none) =
      (((Pivotal.positiveSign h).val : ℂ) / ((parametersOfDiagram I ψ h c).β : ℂ)) • 𝟙 _ := by
  simpa only [balanceWeight_red, Units.val_div_eq_div_val] using
    diagramBalanceEquiv_symm_simple I ψ h c (Pivotal.positiveSign h) none

end TYSemigroups.Diagram.Braiding
