import TYSemigroups.BlackAssociatorExtraction
import TYSemigroups.BlackGradedLines
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Realizing the extracted black associator on the original simple objects -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.BlackAssociator
open BlackGraded
noncomputable section
variable {S k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
variable (X : S → C)
open scoped Classical

private def realizeMap {U V : Line S k} (f : U ⟶ V) : X U.degree ⟶ X V.degree :=
  if h : U.degree = V.degree then f.val • eqToHom (congrArg X h) else 0

private theorem val_add {U V : Line S k} (f g : U ⟶ V) : (f+g).val = f.val+g.val := rfl
private theorem val_smul {U V : Line S k} (c : k) (f : U ⟶ V) : (c • f).val = c*f.val := rfl

/-- The given family of representatives, with the scalar action on morphisms. -/
def lineFunctor : Line S k ⥤ C where
  obj U := X U.degree
  map := realizeMap X
  map_id _ := by simp [realizeMap]
  map_comp {U V W} f g := by
    by_cases h : U.degree = V.degree <;> by_cases h' : V.degree = W.degree
    · simp [realizeMap, h, h', h.trans h', smul_smul, mul_comm]
    · simp [realizeMap, h, h', g.property h']
    · simp [realizeMap, h, h', f.property h]
    · simp [realizeMap, h, h', f.property h]

theorem lineFunctor_map_iso {U V : Line S k} (h : U.degree = V.degree) (u : kˣ) :
    (lineFunctor X).map (Line.unitIso h u).hom = (u : k) • eqToHom (congrArg X h) := by
  simp [lineFunctor, realizeMap, h]

instance : (lineFunctor (k := k) X).Additive where
  map_add := by
    intro U V f g
    by_cases h : U.degree = V.degree <;> simp [lineFunctor, realizeMap, h, val_add, add_smul]

instance : (lineFunctor (k := k) X).Linear k where
  map_smul := by
    intro U V f c
    by_cases h : U.degree = V.degree <;> simp [lineFunctor, realizeMap, h, val_smul, smul_smul]

variable [∀ a, Simple (X a)]
instance : (lineFunctor (k := k) X).Faithful where
  map_injective {U V} f g H := by
    apply Subtype.ext
    by_cases h : U.degree = V.degree
    · rcases U with ⟨u⟩; rcases V with ⟨v⟩; change u = v at h; subst v
      apply smul_left_injective k (id_nonzero (X u))
      simpa [lineFunctor, realizeMap] using H
    · exact (f.property h).trans (g.property h).symm

variable [IsAlgClosed k] [HasKernels C] [∀ a, FiniteDimensional k (X a ⟶ X a)]

theorem lineFunctor_full (labels : ∀ {a b}, (X a ≅ X b) → a = b) :
    (lineFunctor (k := k) X).Full where
  map_surjective {U V} f := by
    rcases U with ⟨a⟩; rcases V with ⟨b⟩
    change X a ⟶ X b at f
    by_cases h : a = b
    · subst b
      obtain ⟨u, hu⟩ := endomorphism_simple_eq_smul_id k f
      exact ⟨⟨u, fun hn => (hn rfl).elim⟩, by simpa [lineFunctor, realizeMap] using hu⟩
    · have hf : f = 0 := by
        by_contra hn
        haveI := isIso_of_hom_simple hn
        exact h (labels (asIso f))
      exact ⟨0, by simp [hf]⟩

variable [Semigroup S] (P : Semigroupal C)
variable (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) (lin : TensorScalars P k)

/-- The given binary vertices are the tensorator. Its coherence is the
change of fusion tree through the actual associator. -/
def lineComparison :
    (Line.semigroupal _ (coefficient_isCocycle P X v lin)).Comparison P (lineFunctor X) where
  «μ» U V := v U.degree V.degree
  natural {U V W Z} f g := by
    rcases U with ⟨a⟩; rcases V with ⟨b⟩; rcases W with ⟨c⟩; rcases Z with ⟨d⟩
    change (v a b).hom ≫ realizeMap X (Line.tensorMap f g) =
      P.tensorMap (realizeMap X f) (realizeMap X g) ≫ (v c d).hom
    by_cases h : a = c <;> by_cases h' : b = d
    · subst c; subst d
      simp [realizeMap, Line.tensor, lin.left, lin.right, P.tensor_id, smul_smul]
    · have hg := g.property h'
      have zeroTensor (u : X a ⟶ X c) : P.tensorMap u (0 : X b ⟶ X d) = 0 := by
        simpa only [zero_smul] using lin.right (0:k) u (0 : X b ⟶ X d)
      simp [realizeMap, Line.tensor, h', hg, zeroTensor]
    · have hf := f.property h
      have zeroTensor (u : X b ⟶ X d) : P.tensorMap (0 : X a ⟶ X c) u = 0 := by
        simpa only [zero_smul] using lin.left (0:k) (0 : X a ⟶ X c) u
      simp [realizeMap, Line.tensor, h, hf, zeroTensor]
    · have hf := f.property h
      have zeroTensor (u : X b ⟶ X d) : P.tensorMap (0 : X a ⟶ X c) u = 0 := by
        simpa only [zero_smul] using lin.left (0:k) (0 : X a ⟶ X c) u
      simp [realizeMap, Line.tensor, h, hf, zeroTensor]
  assoc U V W := by
    change _ ≫ _ ≫ (lineFunctor X).map (Line.unitIso (mul_assoc U.degree V.degree W.degree)
      (coefficient (k := k) P X v U.degree V.degree W.degree)).hom = _
    rw [lineFunctor_map_iso]
    simpa [vertex, Linear.comp_smul] using (fusion_change (k := k) P X v
      (a := U.degree) (b := V.degree) (c := W.degree) rfl rfl (mul_assoc ..) rfl).symm
end
end TYSemigroups.BlackAssociator
