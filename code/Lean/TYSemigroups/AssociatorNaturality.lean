import TYSemigroups.FamilyAssociator

/-! Naturality of a simple-channel matrix extended to graded objects. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) {X Y Z X' Y' Z' : Option S → Type*}
    [∀ r, Fintype (X r)] [∀ r, Fintype (Y r)] [∀ r, Fintype (Z r)]
    [∀ r, Fintype (X' r)] [∀ r, Fintype (Y' r)] [∀ r, Fintype (Z' r)]

private noncomputable abbrev coords (d : Type*) [Fintype d] := Finsupp.linearEquivFunOnFinite k k d

/-- The block map in ordinary coordinates of the tensor of two child maps. -/
noncomputable def tensorBlockMap (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y') :
    TreeBasis.BlockHom k (FusionCopies I X Y) (FusionCopies I X' Y') := fun t =>
  (coords (k := k) _).toLinearMap.comp
    ((tensorCopiesMap I f g t).comp (coords (k := k) _).symm.toLinearMap)

private theorem basisToCoords {d : Type*} [Fintype d] (a : d) :
    coords (k := k) d (Finsupp.single a 1) = Pi.basisFun k d a := by
  classical
  rw [Pi.basisFun_apply, Finsupp.linearEquivFunOnFinite_single]

/-- Inclusion of the tensor of three ordinary vectors at a fixed left bracketing. -/
noncomputable def leftTripleVector {x y z t : Option S} (e : LeftChannel I x y z t)
    (a : X x → k) (b : Y y → k) (c : Z z → k) :=
  fusionVector I e.2 (coords (k := k) _ (fusionVector I e.1.2 a b)) c

noncomputable def rightTripleVector {x y z t : Option S} (e : RightChannel I x y z t)
    (a : X x → k) (b : Y y → k) (c : Z z → k) :=
  fusionVector I e.2 a (coords (k := k) _ (fusionVector I e.1.2 b c))

theorem leftTripleVector_single {x y z t : Option S} (e : LeftChannel I x y z t)
    (a : X x) (b : Y y) (c : Z z) :
    leftTripleVector I e (Pi.basisFun k _ a) (Pi.basisFun k _ b) (Pi.basisFun k _ c) =
      Finsupp.single (leftTripleCopy I a b c e) 1 := by
  simp only [leftTripleVector, fusionVector_basis, basisToCoords, leftTripleCopy]

theorem rightTripleVector_single {x y z t : Option S} (e : RightChannel I x y z t)
    (a : X x) (b : Y y) (c : Z z) :
    rightTripleVector I e (Pi.basisFun k _ a) (Pi.basisFun k _ b) (Pi.basisFun k _ c) =
      Finsupp.single (rightTripleCopy I a b c e) 1 := by
  simp only [rightTripleVector, fusionVector_basis, basisToCoords, rightTripleCopy]

private theorem inner_tensor {x y t : Option S} (h : t ∈ outputs I x y)
    (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y') (a : X x → k) (b : Y y → k) :
    tensorBlockMap I f g t (coords (k := k) _ (fusionVector I h a b)) =
      coords (k := k) _ (fusionVector I h (f _ a) (g _ b)) := by
  simp only [tensorBlockMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, tensorCopiesMap_fusionVector]

private theorem left_tensor {x y z t : Option S} (e : LeftChannel I x y z t)
    (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y') (h : TreeBasis.BlockHom k Z Z')
    (a : X x → k) (b : Y y → k) (c : Z z → k) :
    tensorCopiesMap I (tensorBlockMap I f g) h t (leftTripleVector I e a b c) =
      leftTripleVector I e (f _ a) (g _ b) (h _ c) := by
  rw [leftTripleVector, tensorCopiesMap_fusionVector, inner_tensor]
  rfl

private theorem right_tensor {x y z t : Option S} (e : RightChannel I x y z t)
    (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y') (h : TreeBasis.BlockHom k Z Z')
    (a : X x → k) (b : Y y → k) (c : Z z → k) :
    tensorCopiesMap I f (tensorBlockMap I g h) t (rightTripleVector I e a b c) =
      rightTripleVector I e (f _ a) (g _ b) (h _ c) := by
  rw [rightTripleVector, tensorCopiesMap_fusionVector, inner_tensor]
  rfl

private noncomputable instance rightFinite (x y z t : Option S) : Fintype (RightChannel I x y z t) :=
  Fintype.ofFinite _

omit [∀ r, Fintype (X r)] [∀ r, Fintype (Y r)] [∀ r, Fintype (Z r)] in
private theorem liftColumn (F : SimpleChannelMap (k := k) I) {x y z t : Option S} (e : LeftChannel I x y z t)
    (a : X x) (b : Y y) (c : Z z) :
    liftChannelMap I F t (Finsupp.single (leftTripleCopy I a b c e) 1) =
      ∑ r, (F x y z t (Finsupp.single e 1) r) • Finsupp.single (rightTripleCopy I a b c r) 1 := by
  rw [show Finsupp.single (leftTripleCopy I a b c e) (1 : k) =
    Finsupp.lmapDomain k k (leftTripleCopy I a b c) (Finsupp.single e 1) by simp]
  rw [liftChannelMap_vertex]
  let v := F x y z t (Finsupp.single e 1)
  have expand : v = ∑ r, v r • Finsupp.single r 1 := by
    classical
    ext r
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, Finsupp.smul_apply]
  change Finsupp.lmapDomain k k _ v = _
  conv_lhs => rw [expand]
  simp only [map_sum, map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

private theorem sum_congr_linear {ι j M : Type*} [Fintype ι] [Fintype j] [AddCommGroup M] [Module k M]
    (L : (ι → k) → M) (R : j → (ι → k) → M) (v : ι → k)
    (single : ∀ i, L (Pi.basisFun k ι i) = ∑ j, R j (Pi.basisFun k ι i))
    (Lsum : L (∑ i, v i • Pi.basisFun k ι i) = ∑ i, v i • L (Pi.basisFun k ι i))
    (Rsum : ∀ j, R j (∑ i, v i • Pi.basisFun k ι i) = ∑ i, v i • R j (Pi.basisFun k ι i)) :
    L v = ∑ j, R j v := by
  have repr : (∑ i, v i • Pi.basisFun k ι i) = v := by simpa using (Pi.basisFun k ι).sum_repr v
  rw [← repr, Lsum]
  simp_rw [Rsum, single, Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem liftVector (F : SimpleChannelMap (k := k) I) {x y z t : Option S}
    (e : LeftChannel I x y z t) (a : X x → k) (b : Y y → k) (c : Z z → k) :
    liftChannelMap I F t (leftTripleVector I e a b c) =
      ∑ r, (F x y z t (Finsupp.single e 1) r) • rightTripleVector I r a b c := by
  classical
  have atCopies (i : X x) (j : Y y) (l : Z z) :
      liftChannelMap I F t (leftTripleVector I e (Pi.basisFun k _ i) (Pi.basisFun k _ j) (Pi.basisFun k _ l)) =
      ∑ r, (F x y z t (Finsupp.single e 1) r) •
        rightTripleVector I r (Pi.basisFun k _ i) (Pi.basisFun k _ j) (Pi.basisFun k _ l) := by
    simp only [leftTripleVector_single, rightTripleVector_single, liftColumn]
  have by_a (i : X x) (j : Y y) :
      liftChannelMap I F t (leftTripleVector I e (Pi.basisFun k _ i) (Pi.basisFun k _ j) c) =
      ∑ r, (F x y z t (Finsupp.single e 1) r) •
        rightTripleVector I r (Pi.basisFun k _ i) (Pi.basisFun k _ j) c := by
    apply sum_congr_linear (k := k)
      (fun c : Z z → k => liftChannelMap I F t (leftTripleVector (X := X) (Y := Y) (Z := Z) I e (Pi.basisFun k _ i) (Pi.basisFun k _ j) c))
      (fun r c => (F x y z t (Finsupp.single e 1) r) • rightTripleVector (X := X) (Y := Y) (Z := Z) I r (Pi.basisFun k _ i) (Pi.basisFun k _ j) c) c (fun l => atCopies i j l)
    · simp only [leftTripleVector, map_sum, map_smul]
    · intro r
      simp only [rightTripleVector, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_comm]
  have by_b (i : X x) :
      liftChannelMap I F t (leftTripleVector I e (Pi.basisFun k _ i) b c) =
      ∑ r, (F x y z t (Finsupp.single e 1) r) • rightTripleVector I r (Pi.basisFun k _ i) b c := by
    apply sum_congr_linear (k := k) _ _ b (fun j => by_a i j)
    · simp only [leftTripleVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    · intro r
      simp only [rightTripleVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_comm]
  apply sum_congr_linear (k := k) _ _ a by_b
  · simp only [leftTripleVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  · intro r
    simp only [rightTripleVector, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_comm]

/-- The change of intermediate simple channel commutes with arbitrary linear
maps on the three exterior multiplicity spaces. -/
theorem liftChannelMap_natural (F : SimpleChannelMap (k := k) I)
    (f : TreeBasis.BlockHom k X X') (g : TreeBasis.BlockHom k Y Y') (h : TreeBasis.BlockHom k Z Z')
    (t : Option S) :
    (liftChannelMap I F t).comp (tensorCopiesMap I (tensorBlockMap I f g) h t) =
      (tensorCopiesMap I f (tensorBlockMap I g h) t).comp (liftChannelMap I F t) := by
  apply Finsupp.lhom_ext'
  intro c
  apply LinearMap.ext_ring
  obtain ⟨o,z,⟨x,y,i,j,hxy⟩,l,ht⟩ := c
  let e : LeftChannel I x y z t := ⟨⟨o,hxy⟩,ht⟩
  change liftChannelMap I F t (tensorCopiesMap I (tensorBlockMap I f g) h t
      (Finsupp.single (leftTripleCopy I i j l e) 1)) =
    tensorCopiesMap I f (tensorBlockMap I g h) t (liftChannelMap I F t
      (Finsupp.single (leftTripleCopy I i j l e) 1))
  rw [← leftTripleVector_single]
  rw [left_tensor, liftVector, liftVector, map_sum]
  simp only [map_smul, right_tensor]

open CategoryTheory

private theorem fm_apply {X Y X' Y' : ChannelFamily (Option S) k}
    (f : X ⟶ X') (g : Y ⟶ Y') (t : Option S) (v) :
    familyTensorMap I f g t v = coords (k := k) _ (tensorCopiesMap I
      (X := X.index) (X' := X'.index) (Y := Y.index) (Y' := Y'.index) f g t ((coords (k := k) _).symm v)) := rfl

private theorem fa_apply (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k)*τ^2 = 1)
    (X Y Z : ChannelFamily (Option S) k) (t : Option S) (v) :
    (familyAssociator I χ hτ X Y Z).hom t v = coords (k := k) _
      (liftChannelMap (X := X.index) (Y := Y.index) (Z := Z.index) I
        (fun x y z t => (simpleAssociator I χ hτ x y z t).toLinearMap) t ((coords (k := k) _).symm v)) := rfl

private theorem coords_cancel {ι : Type*} [Finite ι] (v : ι →₀ k) :
    (Finsupp.linearEquivFunOnFinite k k ι).symm (v : ι → k) = v :=
  (Finsupp.linearEquivFunOnFinite k k ι).symm_apply_apply v

theorem familyAssociator_natural (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k)*τ^2 = 1)
    {X Y Z X' Y' Z' : ChannelFamily (Option S) k}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    familyTensorMap I (familyTensorMap I f g) h ≫ (familyAssociator I χ hτ X' Y' Z').hom =
      (familyAssociator I χ hτ X Y Z).hom ≫ familyTensorMap I f (familyTensorMap I g h) := by
  funext t
  apply LinearMap.ext
  intro v
  change (familyAssociator I χ hτ X' Y' Z').hom t
    (familyTensorMap I (familyTensorMap I f g) h t v) =
    familyTensorMap I f (familyTensorMap I g h) t ((familyAssociator I χ hτ X Y Z).hom t v)
  simp only [fa_apply, fm_apply, LinearEquiv.symm_apply_apply]
  apply congrArg (coords (k := k) _)
  dsimp only [familyTensor, ChannelFamily.index] at *
  simp only [LinearEquiv.symm_apply_apply, coords_cancel]
  exact DFunLike.congr_fun (liftChannelMap_natural (X := X.index) (Y := Y.index) (Z := Z.index)
    (X' := X'.index) (Y' := Y'.index) (Z' := Z'.index) I
    (fun x y z t => (simpleAssociator I χ hτ x y z t).toLinearMap) f g h t) _

end TYSemigroups.Diagram
