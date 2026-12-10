import TYSemigroups.BlackGaugeSummands
import TYSemigroups.SemigroupalBiproductEmbedding

/-! # Classification on all finite sums (Theorem 2G.2)

A linear equivalence must carry a singleton to an object with just one
summand. The cochain is a component of its actual tensor comparison. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Gauge
noncomputable section
variable {S T k : Type*} [Field k]

/-- A formal sum with one homogeneous line of degree s. -/
abbrev single (s : S) := (Mat_.embedding (Line S k)).obj (⟨s⟩ : Line S k)
private abbrev FF (F : Space S k ⥤ Space T k) := Mat_.embedding (Line S k) ⋙ F

private instance embeddingLinear : (Mat_.embedding (Line S k)).Linear k where
  map_smul _ _ := rfl

private noncomputable def indexUnique (F : Space S k ⥤ Space T k) [F.Full] [F.Faithful]
    [F.Additive] [F.Linear k] (s : S) : Unique (F.obj (single (k := k) s)).ι :=
  Classical.choice (one_summand_map F (M := single (k := k) s) ⟨inferInstanceAs (Unique PUnit)⟩)

private def ix (F : Space S k ⥤ Space T k) [F.Full] [F.Faithful] [F.Additive] [F.Linear k]
    (s : S) := (indexUnique F s).default

def gradedDegree (F : Space S k ⥤ Space T k) [F.Full] [F.Faithful] [F.Additive] [F.Linear k]
    (s : S) : T := ((F.obj (single (k := k) s)).X (ix F s)).degree

private def objectIso (F : Space S k ⥤ Space T k) [F.Full] [F.Faithful]
    [F.Additive] [F.Linear k] (s : S) :
    F.obj (single (k := k) s) ≅ single (k := k) (gradedDegree F s) := by
  letI := indexUnique F s
  let M := F.obj (single (k := k) s)
  let e : M.ι ≃ PUnit := Equiv.ofUnique _ _
  exact Diagram.permuteIso e (fun i => Line.unitIso
    (congrArg (fun j => (M.X j).degree) (Subsingleton.elim i (ix F s))) 1)

private theorem inverse_degree (E : Space S k ≌ Space T k)
    [E.functor.Additive] [E.functor.Linear k] (s : S) :
    gradedDegree E.inverse (gradedDegree E.functor s) = s := by
  letI := indexUnique E.inverse (gradedDegree E.functor s)
  letI : Unique ((𝟭 (Space S k)).obj (single s)).ι := inferInstanceAs (Unique PUnit)
  exact degree_eq_of_singleton_iso
    ((E.inverse.mapIso (objectIso E.functor s)).symm ≪≫ (E.unitIso.app (single s)).symm)
    (ix E.inverse (gradedDegree E.functor s)) PUnit.unit

variable [Semigroup S] [Semigroup T]
variable {ω : BlackCocycle.Cocycle S kˣ} {η : BlackCocycle.Cocycle T kˣ}
local notation "P" => Line.semigroupal ω.val ω.property
local notation "Q" => Line.semigroupal η.val η.property
local notation "P₊" => semigroupal ω.val ω.property
local notation "Q₊" => semigroupal η.val η.property

variable (E : Semigroupal.Equivalence (BlackGraded.semigroupal (S := S) (k := k) ω.val ω.property) (BlackGraded.semigroupal (S := T) (k := k) η.val η.property))
private abbrev restrictedComparison : (P).Comparison (Q₊) (FF E.underlying.functor) :=
  (Semigroupal.embeddingComparison (P) (Line.tensor_biadditive ω.val ω.property)).comp E.comparison

variable [E.underlying.functor.Additive] [E.underlying.functor.Linear k]
local notation "F" => E.underlying.functor

private def pairUnique {M N : Space T k} [Unique M.ι] [Unique N.ι] :
    Unique (((Q₊).tensor M N).ι) :=
  { default := (default,default), uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }

private theorem degree_mul (a b : S) : gradedDegree (F) (a*b) = gradedDegree (F) a * gradedDegree (F) b := by
  letI := indexUnique (F) a
  letI := indexUnique (F) b
  letI := indexUnique (F) (a*b)
  letI := pairUnique (η := η) (M := (F).obj (single a)) (N := (F).obj (single b))
  let m : (Q₊).tensor ((F).obj (single a)) ((F).obj (single b)) ≅ (F).obj (single (a*b)) := (restrictedComparison E).μ ⟨a⟩ ⟨b⟩
  exact (degree_eq_of_singleton_iso m
    (ix (F) a, ix (F) b) (ix (F) (a*b))).symm

/-- The permutation of the labels is obtained from the image of their lines. -/
def gradedRelabelling : S ≃* T where
  toFun := gradedDegree (F)
  invFun := gradedDegree E.underlying.inverse
  left_inv := inverse_degree E.underlying
  right_inv := by
    letI : E.underlying.symm.functor.Additive := inferInstanceAs E.underlying.inverse.Additive
    letI : E.underlying.symm.functor.Linear k := inferInstanceAs (Functor.Linear k E.underlying.inverse)
    exact inverse_degree E.underlying.symm
  map_mul' := degree_mul E

include E in
private def tensoratorCoefficient (a b : S) : kˣ := by
  letI := indexUnique (F) a
  letI := indexUnique (F) b
  letI := indexUnique (F) (a*b)
  letI := pairUnique (η := η) (M := (F).obj (single a)) (N := (F).obj (single b))
  let m : (Q₊).tensor ((F).obj (single a)) ((F).obj (single b)) ≅ (F).obj (single (a*b)) := (restrictedComparison E).μ ⟨a⟩ ⟨b⟩
  exact singletonIsoScalar m (ix (F) a, ix (F) b) (ix (F) (a*b))

private theorem on_line_map (a b : S) (p : (⟨a⟩ : Line S k) ⟶ ⟨b⟩) :
    (((FF (F)).map p) (ix (F) a) (ix (F) b)).val = p.val := by
  by_cases h : a = b
  · subst b
    have hp : p = p.val • 𝟙 _ := Subtype.ext (mul_one _).symm
    conv_lhs => rw [hp, (FF (F)).map_smul, (FF (F)).map_id]
    change p.val * ((𝟙 ((F).obj (single a))) (ix (F) a) (ix (F) a)).val = _
    rw [Mat_.id_apply_self, Line.scalar_id, mul_one]
  · have hz := p.property h
    have hp : p = 0 := Subtype.ext hz
    rw [hp, Functor.map_zero]
    rfl

private theorem associator_entry (a b c : S) :
    (((Q₊).assocIso ((F).obj (single a)) ((F).obj (single b)) ((F).obj (single c))).hom
      ((ix (F) a,ix (F) b),ix (F) c) (ix (F) a,ix (F) b,ix (F) c)).val =
      η.val (gradedDegree (F) a) (gradedDegree (F) b) (gradedDegree (F) c) := by
  classical
  simp [BlackGraded.semigroupal, Semigroupal.onSums, Semigroupal.MatTensor.associator,
    Diagram.permuteIso, Diagram.permuteMap, Equiv.prodAssoc, gradedDegree, Line.semigroupal]
  split_ifs with h
  · rfl
  · exact (h rfl).elim


theorem class_eq_of_gradedEquivalence :
    BlackCocycle.classOf S kˣ (BlackCocycle.restrict (gradedRelabelling E).toMulHom η) =
      BlackCocycle.classOf S kˣ ω := by
  apply (BlackCocycle.classOf_eq_iff _ _).mpr
  let z : S → S → kˣ := tensoratorCoefficient (ω := ω) (η := η) E
  refine ⟨z, fun a b c => ?_⟩
  let K := restrictedComparison E
  let x := ix (F) a; let y := ix (F) b; let w := ix (F) c
  let i := ix (F) (a*b); let j := ix (F) (b*c)
  let l := ix (F) ((a*b)*c); let m := ix (F) (a*(b*c))
  letI := indexUnique (F) a; letI := indexUnique (F) b; letI := indexUnique (F) c
  letI := indexUnique (F) (a*b); letI := indexUnique (F) (b*c)
  letI := indexUnique (F) ((a*b)*c)
  letI := pairUnique (η := η) (M := (F).obj (single (a*b))) (N := (F).obj (single c))
  letI := pairUnique (η := η) (M := (F).obj (single a)) (N := (F).obj (single (b*c)))
  letI := pairUnique (η := η) (M := (F).obj (single b)) (N := (F).obj (single c))
  letI := pairUnique (η := η) (M := (F).obj (single a))
    (N := (Q₊).tensor ((F).obj (single b)) ((F).obj (single c)))
  have h := congrArg (fun g => (g ((x,y),w) m).val) (K.assoc ⟨a⟩ ⟨b⟩ ⟨c⟩)
  dsimp only at h
  erw [comp_entry (Y := (Q₊).tensor ((F).obj (single (a*b))) ((F).obj (single c))) _ _ _ (i,w) _,
    comp_entry (Y := (F).obj (single ((a*b)*c))) _ _ _ l _,
    comp_entry (Y := (Q₊).tensor ((F).obj (single a)) ((Q₊).tensor ((F).obj (single b)) ((F).obj (single c)))) _ _ _ (x,(y,w)) _,
    comp_entry (Y := (Q₊).tensor ((F).obj (single a)) ((F).obj (single (b*c)))) _ _ _ (x,j) _] at h
  change ((z a b : k) * ((𝟙 ((F).obj (single c))) w w).val) *
    ((z (a*b) c : k) * (((FF (F)).map ((P).assocIso ⟨a⟩ ⟨b⟩ ⟨c⟩).hom) l m).val) =
      _ * ((((𝟙 ((F).obj (single a))) x x).val * (z b c : k)) * (z a (b*c) : k)) at h
  rw [Mat_.id_apply_self, Line.scalar_id, Mat_.id_apply_self, Line.scalar_id] at h
  erw [on_line_map E ((a*b)*c) (a*(b*c)) ((P).assocIso ⟨a⟩ ⟨b⟩ ⟨c⟩).hom, associator_entry E a b c] at h
  apply Units.ext
  change (ω.val a b c : k) = (η.val (gradedDegree (F) a) (gradedDegree (F) b) (gradedDegree (F) c) : k) * _
  simp only [BlackCocycle.coboundary, Units.val_mul, Units.val_div_eq_div_val]
  field_simp
  simpa only [Line.semigroupal, Line.scalar_unitIso, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using h

/-- All linear strong equivalences on finite sums, with the induced label
permutation and cohomology condition. -/
theorem gradedEquivalence_iff :
    (∃ K : Semigroupal.Equivalence (P₊) (Q₊), K.underlying.functor.Additive ∧ K.underlying.functor.Linear k) ↔
    ∃ f : S ≃* T, BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) =
      BlackCocycle.classOf S kˣ ω := by
  constructor
  · rintro ⟨K,hA,hL⟩; exact ⟨gradedRelabelling K, class_eq_of_gradedEquivalence K⟩
  · rintro ⟨f,h⟩
    let e := gaugeEquivalence f h
    letI : e.underlying.functor.Additive := inferInstanceAs (relabel (k := k) f.toEquiv).Additive
    letI : e.underlying.functor.Linear k := inferInstanceAs (Functor.Linear k (relabel (k := k) f.toEquiv))
    exact ⟨e.onSums _ _, inferInstanceAs (Semigroupal.entryFunctor e.underlying.functor).Additive,
      inferInstanceAs (Functor.Linear k (Semigroupal.entryFunctor e.underlying.functor))⟩

/-- Classify equivalences carrying each simple to the prescribed label.
Taking the identity relabelling gives the label-preserving H³ classification. -/
theorem gradedEquivalence_with_labels_iff (f : S ≃* T) :
    (∃ K : Semigroupal.Equivalence (P₊) (Q₊), K.underlying.functor.Additive ∧
      K.underlying.functor.Linear k ∧
      ∀ a : S, Nonempty (K.underlying.functor.obj (single a) ≅ single (f a))) ↔
    BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) = BlackCocycle.classOf S kˣ ω := by
  constructor
  · rintro ⟨K,hA,hL,h⟩
    have eq : gradedRelabelling K = f := by
      ext a
      letI := indexUnique K.underlying.functor a
      letI : Unique (single (k := k) (f a)).ι := inferInstanceAs (Unique PUnit)
      exact degree_eq_of_singleton_iso (h a).some (ix K.underlying.functor a) PUnit.unit
    simpa only [eq] using class_eq_of_gradedEquivalence K
  · intro h
    let e := gaugeEquivalence f h
    letI : e.underlying.functor.Additive := inferInstanceAs (relabel (k := k) f.toEquiv).Additive
    letI : e.underlying.functor.Linear k := inferInstanceAs (Functor.Linear k (relabel (k := k) f.toEquiv))
    exact ⟨e.onSums _ _, inferInstanceAs (Semigroupal.entryFunctor e.underlying.functor).Additive,
      inferInstanceAs (Functor.Linear k (Semigroupal.entryFunctor e.underlying.functor)),
      fun a => ⟨Iso.refl _⟩⟩

end
end TYSemigroups.BlackGraded.Gauge
