import TYSemigroups.BlackSimpleRealization
import TYSemigroups.BlackGradedComparison
import TYSemigroups.DiagramSemigroupal
import TYSemigroups.BlackSnake
import TYSemigroups.RedCellColumns

/-! # The full black subcategory of TY diagrams (Proposition 5D.6)

The strong tensor map on homogeneous lines is the black multiplication vertex.
Its coherence is the all-black recoupling relation in the TY quotient. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.Diagram.BlackStrands
open BlackGraded
open scoped Classical
noncomputable section
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ

theorem trivialCocycle : BlackCocycle.IsCocycle (1 : S → S → S → kˣ) := by intro a b c d; simp

def strand (a : S) : Object D := ⟨.one (some a)⟩

/-- A black line is sent to the literal black one-strand word. -/
abbrev lineFunctor : Line S k ⥤ Object D :=
  BlackAssociator.lineFunctor (k := k) (strand I χ (τ := τ))

private theorem map_same {a : S} (f : (⟨a⟩ : Line S k) ⟶ ⟨a⟩) :
    (lineFunctor I χ (τ := τ)).map f = f.val • 𝟙 (strand I χ (τ := τ) a) := by
  have eq : f = f.val • (𝟙 (⟨a⟩ : Line S k)) := Subtype.ext (mul_one f.val).symm
  conv_lhs => rw [eq, Functor.map_smul, (lineFunctor I χ (τ := τ)).map_id]
  rfl

private theorem prod_cast (a b c d : S) (h : a*b=c) (he : c=d) :
    (blackProductIso I χ (τ := τ) a b c h).hom ≫ eqToHom (congrArg (strand I χ (τ := τ)) he) =
      (blackProductIso I χ (τ := τ) a b d (h.trans he)).hom := by subst d; simp

local notation "P" => Line.semigroupal (1 : S → S → S → kˣ) trivialCocycle
local notation "Q" => wordSemigroupal D

/-- Strong comparison on simple black lines, with the fusion projection as tensorator. -/
def lineComparison : (P).Comparison (Q) (lineFunctor I χ (τ := τ)) where
  «μ» U V := blackProductIso I χ U.degree V.degree _ rfl
  natural {U V W Z} f g := by
    rcases U with ⟨a⟩; rcases V with ⟨b⟩; rcases W with ⟨c⟩; rcases Z with ⟨d⟩
    by_cases h : a = c <;> by_cases h' : b = d
    · subst c d
      change _ ≫ (lineFunctor I χ).map (Line.tensorMap f g) =
        tensorQ D ((lineFunctor I χ).map f) ((lineFunctor I χ).map g) ≫ _
      rw [map_same, map_same, map_same]
      simp only [Line.scalar_tensorMap, map_smul, LinearMap.smul_apply, smul_smul,
        Linear.comp_smul, Linear.smul_comp, Category.comp_id]
      have h0 := (Q).tensor_id (strand I χ a) (strand I χ b)
      change tensorQ D (𝟙 (strand I χ a)) (𝟙 (strand I χ b)) =
        𝟙 (wordTensor D (strand I χ a) (strand I χ b)) at h0
      erw [h0]
      change (f.val*g.val) • ((blackProductIso I χ a b (a*b) rfl).hom ≫ 𝟙 _) =
        ((g.val*f.val) • 𝟙 (wordTensor D (strand I χ a) (strand I χ b))) ≫ _
      simp [Linear.smul_comp, mul_comm]
      rfl
    · have z : g = 0 := Subtype.ext (g.property h')
      subst g
      have hz : Line.tensorMap f (0 : (⟨b⟩ : Line S k) ⟶ ⟨d⟩) = 0 := Subtype.ext (mul_zero _)
      change _ ≫ (lineFunctor I χ).map (Line.tensorMap f 0) =
        tensorQ D _ ((lineFunctor I χ).map (0 : (⟨b⟩ : Line S k) ⟶ ⟨d⟩)) ≫ _
      rw [hz, Functor.map_zero, Functor.map_zero, map_zero, comp_zero, zero_comp]
    all_goals
      have z : f = 0 := Subtype.ext (f.property h)
      subst f
      have hz : Line.tensorMap (0 : (⟨a⟩ : Line S k) ⟶ ⟨c⟩) g = 0 := Subtype.ext (zero_mul _)
      change _ ≫ (lineFunctor I χ).map (Line.tensorMap 0 g) =
        tensorQ D ((lineFunctor I χ).map (0 : (⟨a⟩ : Line S k) ⟶ ⟨c⟩)) _ ≫ _
      rw [hz, Functor.map_zero, Functor.map_zero, map_zero, LinearMap.zero_apply, comp_zero, zero_comp]
  assoc U V W := by
    rcases U with ⟨a⟩; rcases V with ⟨b⟩; rcases W with ⟨c⟩
    let v (x y : S) := blackProductIso I χ (τ := τ) x y (x*y) rfl
    change tensorQ D (v a b).hom (𝟙 (strand I χ c)) ≫ (v (a*b) c).hom ≫
        (lineFunctor I χ).map (Line.unitIso (X := ⟨(a*b)*c⟩) (Y := ⟨a*(b*c)⟩) (mul_assoc ..) 1).hom =
      𝟙 _ ≫ tensorQ D (𝟙 (strand I χ a)) (v b c).hom ≫ (v a (b*c)).hom
    rw [Category.id_comp, BlackAssociator.lineFunctor_map_iso]
    simp only [Units.val_one, one_smul]
    rw [prod_cast I χ (a*b) c _ _ rfl (mul_assoc a b c)]
    exact blackProduct_associative I χ a b c _ _ _ rfl rfl (mul_assoc ..)

variable [Fintype S] [hτ : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hτ.out

instance lineFull : (lineFunctor I χ (τ := τ)).Full where
  map_surjective {U V} f := by
    rcases U with ⟨a⟩; rcases V with ⟨b⟩
    by_cases h : a = b
    · subst b
      let E := RedCells.rootEndEquiv I χ τ H (some a)
      refine ⟨⟨E f, fun h => (h rfl).elim⟩, ?_⟩
      rw [map_same]
      exact (RedCells.rootEndEquiv_symm_apply I χ τ H _ _).symm.trans (E.symm_apply_apply f)
    · refine ⟨0, ?_⟩
      rw [Functor.map_zero]
      let B := fixedTreeBasis I χ τ H (.one (some a)) (.one (some b))
      apply B.repr.injective
      ext ⟨r, i, j⟩
      change FusionProjection I (.of (some a)) r at i
      change FusionProjection I (.of (some b)) r at j
      cases i; cases j
      exact (h rfl).elim

instance lineFaithful : (lineFunctor I χ (τ := τ)).Faithful where
  map_injective {U V} f g e := by
    rcases U with ⟨a⟩; rcases V with ⟨b⟩
    apply Subtype.ext
    by_cases h : a = b
    · subst b
      rw [map_same, map_same] at e
      exact smul_left_injective k (strand_identity_ne_zero I χ τ H (some a)) e
    · exact (f.property h).trans (g.property h).symm

/-- Inclusion of the untwisted S-graded additive category, with its actual
black strands as the entries of the image matrix. -/
abbrev gradedFunctor : Space S k ⥤ Mat_ (Object D) :=
  Semigroupal.entryFunctor (lineFunctor I χ (τ := τ))

omit [Fintype S] hτ in
theorem diagramBiadditive : (Q).Biadditive where
  zero_left f := by change tensorQ D 0 f = 0; simp
  zero_right f := by change tensorQ D f 0 = 0; simp
  add_left f g h := by change tensorQ D (f+g) h = _; simp only [map_add, LinearMap.add_apply]; rfl
  add_right f g h := by change tensorQ D f (g+h) = _; exact map_add _ _ _

/-- The comparison on all finite sums, landing in the existing TY additive
semigroupal category. -/
def gradedComparison : (BlackGraded.semigroupal (1 : S → S → S → kˣ) trivialCocycle).Comparison
    (additiveSemigroupal D) (gradedFunctor I χ (τ := τ)) :=
  (lineComparison I χ).onSums _ (diagramBiadditive I χ)

theorem gradedFullyFaithful :
    (gradedFunctor I χ (τ := τ)).Full ∧ (gradedFunctor I χ (τ := τ)).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- A based finite sum entirely of actual black strands. -/
def blackSum {n : ℕ} (v : Fin n → S) : Mat_ (Object D) := ⟨Fin n, fun i => strand I χ (v i)⟩

omit [Fintype S] hτ in
/-- The essential image consists exactly of the sums isomorphic to finite
sums of black strands, with the empty sum included. -/
theorem mem_essImage_iff (M : Mat_ (Object D)) :
    (gradedFunctor I χ (τ := τ)).essImage M ↔ ∃ (n : ℕ) (v : Fin n → S), Nonempty (blackSum I χ v ≅ M) := by
  constructor
  · rintro ⟨K, ⟨e⟩⟩
    let d := (Fintype.equivFin K.ι).symm
    let v (j : Fin (Fintype.card K.ι)) := (K.X (d j)).degree
    refine ⟨_, v, ⟨?_ ≪≫ e⟩⟩
    exact permuteIso d (fun _ => Iso.refl _)
  · rintro ⟨n,v,h⟩
    exact ⟨⟨Fin n, fun i => ⟨v i⟩⟩, h⟩

end
end TYSemigroups.Diagram.BlackStrands
