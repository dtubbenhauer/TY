import TYSemigroups.BlackGradedComparison
import TYSemigroups.SemigroupalBraiding

/-! # Braidings extend uniquely over a matrix additive envelope

Naturality against the inclusions of individual summands determines every
matrix row of any crossing. The hexagons can therefore be tested on the
original objects. No tensor unit is required. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Semigroupal
open Diagram (permuteMap permuteIso permute_naturality sumIn)
open MatTensor
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] {P : Semigroupal C} (H : P.Biadditive)
local notation "Q" => P.onSums H
local notation "ι" => Mat_.embedding C

def Crossing.onSums (c : P.Crossing) : (Q).Crossing where
  app M N := permuteIso (Equiv.prodComm M.ι N.ι) (fun i => c.app (M.X i.1) (N.X i.2))
  natural {M N M' N'} f g := by
    symm
    apply permute_naturality
    intro i j
    exact (c.natural (f i.1 j.1) (g i.2 j.2)).symm

private theorem onSums_hom (c : P.Crossing) (M N : Mat_ C) :
    ((c.onSums H).app M N).hom =
    permuteMap (M := obj P M N) (N := obj P N M) (Equiv.prodComm _ _)
      (fun i => (c.app (M.X i.1) (N.X i.2)).hom) := rfl

private theorem at_graph {M N : Mat_ C} (e : M.ι ≃ N.ι) (a : ∀ i, M.X i ⟶ N.X (e i)) (i : M.ι) :
    permuteMap e a i (e i) = a i := by simp [permuteMap]

private theorem of_permute_eq {M N : Mat_ C} {e : M.ι ≃ N.ι} {a b : ∀ i, M.X i ⟶ N.X (e i)}
    (h : permuteMap e a = permuteMap e b) (i : M.ι) : a i = b i :=
  (at_graph e a i).symm.trans ((congrArg (fun f => f i (e i)) h).trans (at_graph e b i))

private theorem onSums_inv (c : P.Crossing) (M N : Mat_ C) :
    ((c.onSums H).app M N).inv =
    permuteMap (M := obj P N M) (N := obj P M N) (Equiv.prodComm _ _)
      (fun i => (c.app (M.X i.2) (N.X i.1)).inv) := by
  apply Mat_.hom_ext
  rintro ⟨i,j⟩ ⟨x,y⟩
  simp [Crossing.onSums, permuteIso, permuteMap, Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap_prod_mk]
  rfl

theorem Crossing.onSums_reverse (c : P.Crossing) : (c.onSums H).reverse = c.reverse.onSums H := by
  apply Crossing.ext; funext M N; apply Iso.ext
  exact onSums_inv H c N M

theorem Crossing.onSums_hexagon_iff (c : P.Crossing) :
    (c.onSums H).Hexagon ↔ c.Hexagon := by
  change (∀ M N K : Mat_ C, (associator P M N K).hom ≫ _ ≫ _ = _) ↔ _
  have formula (M N K : Mat_ C) :
      ((Q).assocIso M N K).hom ≫ ((c.onSums H).app M ((Q).tensor N K)).hom ≫ ((Q).assocIso N K M).hom =
        (Q).tensorMap (((c.onSums H).app M N).hom) (𝟙 K) ≫ ((Q).assocIso N M K).hom ≫
        (Q).tensorMap (𝟙 N) (((c.onSums H).app M K).hom) ↔
      ∀ (i : M.ι) (j : N.ι) (l : K.ι),
        (P.assocIso (M.X i) (N.X j) (K.X l)).hom ≫ (c.app (M.X i) (P.tensor (N.X j) (K.X l))).hom ≫
          (P.assocIso (N.X j) (K.X l) (M.X i)).hom =
        P.tensorMap (c.app (M.X i) (N.X j)).hom (𝟙 (K.X l)) ≫
          (P.assocIso (N.X j) (M.X i) (K.X l)).hom ≫ P.tensorMap (𝟙 (N.X j)) (c.app (M.X i) (K.X l)).hom := by
    change (associator P M N K).hom ≫ ((c.onSums H).app M (obj P N K)).hom ≫ (associator P N K M).hom =
      map P (((c.onSums H).app M N).hom) (𝟙 K) ≫ (associator P N M K).hom ≫
      map P (𝟙 N) (((c.onSums H).app M K).hom) ↔ _
    simp only [associator_hom, onSums_hom, ← permute_id K, ← permute_id N, map_permute P H, permute_comp]
    constructor
    · intro h i j l
      let s := ((i,j),l)
      exact of_permute_eq h s
    · intro h
      exact permute_ext _ fun i => h i.1.1 i.1.2 i.2
  exact ⟨fun h X Y Z => (formula ((ι).obj X) ((ι).obj Y) ((ι).obj Z)).mp (h ..) .unit .unit .unit,
    fun h M N K => (formula M N K).mpr fun i j l => h ..⟩

include H in
private theorem sumIn_tensor_pre {M N K : Mat_ C} (i : M.ι) (j : N.ι) (f : obj P M N ⟶ K) (l : K.ι) :
    (map P (sumIn M i) (sumIn N j) ≫ f) (.unit,.unit) l = f (i,j) l := by
  classical
  rw [Mat_.comp_apply]
  change (∑ v : M.ι × N.ι, _) = _
  rw [Finset.sum_eq_single (i,j)]
  · simp [map, sumIn, P.tensor_id]
    apply Category.id_comp
  · rintro ⟨a,b⟩ _ h
    by_cases hi : i = a
    · subst a; have hj : j ≠ b := fun e => h (by rw [e])
      simp [map, sumIn, hj, H.zero_right]
    · simp [map, sumIn, hi, H.zero_left]
  · simp

private theorem one_comp {M K : Mat_ C} {U V : C}
    (f : M ⟶ obj P ((ι).obj U) ((ι).obj V)) (g : obj P ((ι).obj U) ((ι).obj V) ⟶ K) (i : M.ι) (j : K.ι) :
    (f ≫ g) i j = f i (.unit,.unit) ≫ g (.unit,.unit) j := by
  change (∑ v : PUnit × PUnit, _) = _
  simp [Fintype.sum_prod_type]

def Crossing.onEntries (c : (Q).Crossing) : P.Crossing where
  app X Y := {
    hom := (c.app ((ι).obj X) ((ι).obj Y)).hom (.unit,.unit) (.unit,.unit)
    inv := (c.app ((ι).obj X) ((ι).obj Y)).inv (.unit,.unit) (.unit,.unit)
    hom_inv_id := by
      simpa only [one_comp, Mat_.id_apply_self] using
        congrArg (fun f => f (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) (c.app ((ι).obj X) ((ι).obj Y)).hom_inv_id
    inv_hom_id := by
      simpa only [one_comp, Mat_.id_apply_self] using
        congrArg (fun f => f (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) (c.app ((ι).obj X) ((ι).obj Y)).inv_hom_id }
  natural f g := by
    simpa only [one_comp] using
      congrArg (fun h => h (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) (c.natural ((ι).map f) ((ι).map g))

theorem Crossing.entries_onSums (c : P.Crossing) : (c.onSums H).onEntries H = c := by
  apply Crossing.ext; funext X Y; apply Iso.ext
  change ((c.onSums H).app ((ι).obj X) ((ι).obj Y)).hom _ _ = _
  rw [onSums_hom]
  apply at_graph

theorem Crossing.onSums_entries (c : (Q).Crossing) : (c.onEntries H).onSums H = c := by
  apply Crossing.ext; funext M N; apply Iso.ext; apply Mat_.hom_ext
  rintro ⟨i,j⟩ ⟨b,a⟩
  have h := congrArg (fun f => f (PUnit.unit,PUnit.unit) (b,a)) (c.natural (sumIn M i) (sumIn N j))
  change (map P (sumIn M i) (sumIn N j) ≫ _) _ _ = (_ ≫ map P (sumIn N j) (sumIn M i)) _ _ at h
  rw [sumIn_tensor_pre H] at h
  rw [h, Mat_.comp_apply, onSums_hom]
  by_cases hi : i = a <;> by_cases hj : j = b
  · subst a; subst b
    simp [Crossing.onEntries, permuteMap, map, sumIn, obj, onSums, Mat_.embedding, Fintype.sum_prod_type, Equiv.prodComm, P.tensor_id]
  · simp [permuteMap, map, sumIn, obj, onSums, Mat_.embedding, Fintype.sum_prod_type, Equiv.prodComm, hj, H.zero_left]
  · simp [permuteMap, map, sumIn, obj, onSums, Mat_.embedding, Fintype.sum_prod_type, Equiv.prodComm, hi, H.zero_right]
  · simp [permuteMap, map, sumIn, obj, onSums, Mat_.embedding, Fintype.sum_prod_type, Equiv.prodComm, hj, H.zero_left]

/-- Restriction to homogeneous summands is a bijection on actual braidings. -/
def braidingOnSumsEquiv : P.Braiding ≃ (Q).Braiding where
  toFun c := ⟨c.toCrossing.onSums H, (c.toCrossing.onSums_hexagon_iff H).mpr c.hexagon, by
    rw [Crossing.onSums_reverse]; exact (c.toCrossing.reverse.onSums_hexagon_iff H).mpr c.reverse_hexagon⟩
  invFun c := ⟨c.toCrossing.onEntries H, (Crossing.onSums_hexagon_iff ..).mp
    (by rw [Crossing.onSums_entries]; exact c.hexagon), (Crossing.onSums_hexagon_iff ..).mp
    (by rw [← Crossing.onSums_reverse, Crossing.onSums_entries]; exact c.reverse_hexagon)⟩
  left_inv c := Braiding.ext (by exact congrArg Crossing.app (Crossing.entries_onSums H c.toCrossing))
  right_inv c := Braiding.ext (by exact congrArg Crossing.app (Crossing.onSums_entries H c.toCrossing))
end
end TYSemigroups.Semigroupal
