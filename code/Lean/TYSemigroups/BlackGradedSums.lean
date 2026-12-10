import TYSemigroups.BlackGradedLines
import TYSemigroups.AdditiveAssociatorNaturality
import TYSemigroups.AdditivePentagon

/-! The tensor in the matrix additive envelope of a semigroupal category. An
associator simultaneously permutes the summands and applies the given simple
associator. Applied to homogeneous lines this gives the entire category of
finite, based, semigroup-graded vector spaces with the specified cocycle. -/
open CategoryTheory
namespace TYSemigroups
namespace Semigroupal

variable {C : Type*} [Category C] [Preadditive C] (P : Semigroupal C)

/-- Additivity in each of the two arguments of the semigroupal tensor. -/
structure Biadditive : Prop where
  zero_left : ∀ {X Y Z T : C} (g : Z ⟶ T), P.tensorMap (0 : X ⟶ Y) g = 0
  zero_right : ∀ {X Y Z T : C} (f : X ⟶ Y), P.tensorMap f (0 : Z ⟶ T) = 0
  add_left : ∀ {X Y Z T : C} (f f' : X ⟶ Y) (g : Z ⟶ T),
    P.tensorMap (f + f') g = P.tensorMap f g + P.tensorMap f' g
  add_right : ∀ {X Y Z T : C} (f : X ⟶ Y) (g g' : Z ⟶ T),
    P.tensorMap f (g + g') = P.tensorMap f g + P.tensorMap f g'

namespace MatTensor
open Diagram (permuteMap permuteMap_post permuteIso permute_naturality)

def obj (M N : Mat_ C) : Mat_ C where
  ι := M.ι × N.ι
  X ij := P.tensor (M.X ij.1) (N.X ij.2)

def map {M N M' N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') : obj P M N ⟶ obj P M' N' :=
  fun i j => P.tensorMap (f i.1 j.1) (g i.2 j.2)

variable (hP : Biadditive P)

include hP in
theorem map_comp {L M N L' M' N' : Mat_ C}
    (f : L ⟶ M) (g : M ⟶ N) (h : L' ⟶ M') (j : M' ⟶ N') :
    map P (f ≫ g) (h ≫ j) = map P f h ≫ map P g j := by
  apply Mat_.hom_ext
  intro a b
  let left (v : L'.X a.2 ⟶ N'.X b.2) :
      (L.X a.1 ⟶ N.X b.1) →+ (P.tensor (L.X a.1) (L'.X a.2) ⟶ P.tensor (N.X b.1) (N'.X b.2)) :=
    { toFun := fun u => P.tensorMap u v, map_zero' := hP.zero_left _, map_add' := fun _ _ => hP.add_left .. }
  let right (u : L.X a.1 ⟶ N.X b.1) :
      (L'.X a.2 ⟶ N'.X b.2) →+ (P.tensor (L.X a.1) (L'.X a.2) ⟶ P.tensor (N.X b.1) (N'.X b.2)) :=
    { toFun := fun v => P.tensorMap u v, map_zero' := hP.zero_right _, map_add' := fun _ _ => hP.add_right .. }
  change left _ (∑ i, f a.1 i ≫ g i b.1) = ∑ ij : M.ι × M'.ι, _
  rw [map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change right _ (∑ l, h a.2 l ≫ j l b.2) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => P.tensor_comp ..

/-- Composition of sparse matrices supported on the graphs of equivalences. -/
theorem permute_comp {M N Q : Mat_ C} (e : M.ι ≃ N.ι) (d : N.ι ≃ Q.ι)
    (a : ∀ i, M.X i ⟶ N.X (e i)) (b : ∀ j, N.X j ⟶ Q.X (d j)) :
    permuteMap e a ≫ permuteMap d b =
    permuteMap (e.trans d) (fun i => a i ≫ b (e i)) := by
  classical
  apply Mat_.hom_ext
  intro i j
  rw [permuteMap_post]
  by_cases h : d (e i) = j
  · subst j; simp [permuteMap]
  · simp [permuteMap, h]

theorem permute_id (M : Mat_ C) : permuteMap (Equiv.refl M.ι) (fun i => 𝟙 (M.X i)) = 𝟙 M :=
  Diagram.relabel_id M

include hP in
theorem map_permute {M M' N N' : Mat_ C} (e : M.ι ≃ M'.ι) (d : N.ι ≃ N'.ι)
    (a : ∀ i, M.X i ⟶ M'.X (e i)) (b : ∀ j, N.X j ⟶ N'.X (d j)) :
    map P (permuteMap e a) (permuteMap d b) =
    permuteMap (M := obj P M N) (N := obj P M' N') (e.prodCongr d)
      (fun ij => P.tensorMap (a ij.1) (b ij.2)) := by
  classical
  apply Mat_.hom_ext
  rintro ⟨i,j⟩ ⟨x,y⟩
  by_cases hx : e i = x <;> by_cases hy : d j = y
  · subst x y; simp [map, permuteMap]; exact (if_pos rfl).symm
  · have H : (e.prodCongr d) (i,j) ≠ (x,y) := fun h => hy (congrArg Prod.snd h)
    simp [map, permuteMap, hy, H, hP.zero_right]
    split_ifs with h
    · exact (H h).elim
    · rfl
  · have H : (e.prodCongr d) (i,j) ≠ (x,y) := fun h => hx (congrArg Prod.fst h)
    simp [map, permuteMap, hx, H, hP.zero_left]
    split_ifs with h
    · exact (H h).elim
    · rfl
  · have H : (e.prodCongr d) (i,j) ≠ (x,y) := fun h => hx (congrArg Prod.fst h)
    simp [map, permuteMap, hx, H, hP.zero_left]
    split_ifs with h
    · exact (H h).elim
    · rfl

include hP in
theorem map_id (M N : Mat_ C) : map P (𝟙 M) (𝟙 N) = 𝟙 (obj P M N) := by
  rw [← permute_id M, ← permute_id N, map_permute P hP, ← permute_id (obj P M N)]
  simp only [P.tensor_id]
  rfl

noncomputable def associator (L M N : Mat_ C) :
    obj P (obj P L M) N ≅ obj P L (obj P M N) :=
  permuteIso (Equiv.prodAssoc _ _ _) (fun i => P.assocIso (L.X i.1.1) (M.X i.1.2) (N.X i.2))

theorem associator_natural {L M N L' M' N' : Mat_ C}
    (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N') :
    map P (map P f g) h ≫ (associator P L' M' N').hom =
      (associator P L M N).hom ≫ map P f (map P g h) := by
  symm
  apply permute_naturality (M := obj P (obj P L M) N) (N := obj P L (obj P M N))
    (P := obj P (obj P L' M') N') (Q := obj P L' (obj P M' N'))
    (e := Equiv.prodAssoc L.ι M.ι N.ι) (s := Equiv.prodAssoc L'.ι M'.ι N'.ι)
  intro v w
  exact (P.assoc_natural (f v.1.1 w.1.1) (g v.1.2 w.1.2) (h v.2 w.2)).symm

theorem associator_hom (L M N : Mat_ C) :
    (associator P L M N).hom =
      permuteMap (M := obj P (obj P L M) N) (N := obj P L (obj P M N))
      (Equiv.prodAssoc _ _ _) (fun i => (P.assocIso (L.X i.1.1) (M.X i.1.2) (N.X i.2)).hom) := rfl

theorem permute_ext {M N : Mat_ C} (e : M.ι ≃ N.ι)
    {a b : ∀ i, M.X i ⟶ N.X (e i)} (h : ∀ i, a i = b i) :
    permuteMap e a = permuteMap e b := congrArg (permuteMap e) (funext h)

include hP in
theorem pentagon (W X Y Z : Mat_ C) :
    map P (associator P W X Y).hom (𝟙 Z) ≫ (associator P W (obj P X Y) Z).hom ≫
    map P (𝟙 W) (associator P X Y Z).hom =
      (associator P (obj P W X) Y Z).hom ≫ (associator P W X (obj P Y Z)).hom := by
  simp only [associator_hom, ← permute_id W, ← permute_id Z, map_permute P hP, permute_comp]
  apply permute_ext
  intro i
  exact P.pentagon (W.X i.1.1.1) (X.X i.1.1.2) (Y.X i.1.2) (Z.X i.2)
end MatTensor

/-- Additive extension of a biadditive semigroupal structure to all finite
matrices. No choice of unit in the object semigroup is required. -/
noncomputable def onSums (hP : Biadditive P) : Semigroupal (Mat_ C) where
  tensor := MatTensor.obj P
  tensorMap := MatTensor.map P
  tensor_id := MatTensor.map_id P hP
  tensor_comp f g h j := MatTensor.map_comp P hP f h g j
  assocIso := MatTensor.associator P
  assoc_natural := MatTensor.associator_natural P
  pentagon := MatTensor.pentagon P hP
end Semigroupal

namespace BlackGraded
variable {S k : Type*} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

theorem Line.tensor_biadditive : (Line.semigroupal ω hω).Biadditive where
  zero_left _ := Subtype.ext (zero_mul _)
  zero_right _ := Subtype.ext (mul_zero _)
  add_left _ _ _ := Subtype.ext (add_mul ..)
  add_right _ _ _ := Subtype.ext (mul_add ..)

/-- The category of finite based S-graded vector spaces. Its matrices have
a scalar entry only when the two summands have the same degree. -/
abbrev Space (S k : Type*) [Field k] := Mat_ (Line S k)

/-- Convolution tensor and the specified ω-associator on all finite sums. -/
noncomputable def semigroupal : Semigroupal (Space S k) :=
  (Line.semigroupal ω hω).onSums (Line.tensor_biadditive ω hω)

end BlackGraded
end TYSemigroups
