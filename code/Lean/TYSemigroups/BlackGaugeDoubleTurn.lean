import TYSemigroups.BlackGaugeTurn
import TYSemigroups.DoubleMateComparison

/-! # Turning a unit multiplication vertex twice (2F.6)
The second turn uses the reversed nested cup. Its coefficient is forced by
the cup identity for mates. This gives the tensor square for the proposed
pivotal component on the actual binary vertex. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Duality
noncomputable section
variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
  (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
local notation "V" => Space S k
local notation "L" => Gauge.single (k:=k)
local notation "D" => exactPair ω hω hn
local notation "M" => merge ω hω hn

def unitTriple (g : Sˣ) :
    letI := monoidal ω hω hn
    Pivotal.PairedTriple V := by
  letI := monoidal ω hω hn
  exact ⟨L (g:S), L (↑g⁻¹:S), L (↑g⁻¹⁻¹:S), D g, D g⁻¹⟩

theorem merge_isIso (g h : S) :
    letI := monoidal ω hω hn
    IsIso (M g h) := by
  letI := monoidal ω hω hn
  let split : L (g*h) ⟶ L g ⊗ L h := fun _ _ => 𝟙 _
  refine ⟨split,?_,?_⟩ <;> apply Mat_.hom_ext
  · rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [Mat_.comp_apply, merge,split]
  · rintro ⟨⟩ ⟨⟩
    rw [Mat_.comp_apply]
    change (∑ _ : PUnit × PUnit, (𝟙 _ ≫ 𝟙 _)) = _
    simp [Fintype.sum_prod_type]

set_option maxHeartbeats 1000000 in
theorem nestedCup_entry (g h : Sˣ) :
    letI := monoidal ω hω hn
    ((Pivotal.nested (D g) (D h)).coevaluation' PUnit.unit ((PUnit.unit,PUnit.unit),(PUnit.unit,PUnit.unit))).val =
      (kappa ω g h : k) := by
  letI := monoidal ω hω hn
  letI (s : S) : Unique (L s).ι := inferInstanceAs (Unique PUnit)
  letI : Unique (𝟙_ V).ι := inferInstanceAs (Unique PUnit)
  letI (X Y : V) [Unique X.ι] [Unique Y.ι] : Unique (X⊗Y).ι :=
    { default := (default,default), uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  let p := Pivotal.nested (D g) (D h)
  let q := D (g*h)
  let f := M (g:S) (h:S)
  have c : q.coevaluation' ≫ L (↑(g*h):S) ◁ Pivotal.mate p q f =
      p.coevaluation' ≫ f ▷ (L (↑h⁻¹:S) ⊗ L (↑g⁻¹:S)) :=
    @coevaluation_comp_rightAdjointMate V _ _ _ _ {rightDual := _, exact := p}
      {rightDual := _, exact := q} f
  rw [show Pivotal.mate p q f = _ from turnedMerge ω hω hn g h] at c
  have hc := congrArg (fun a => (a PUnit.unit (PUnit.unit,(PUnit.unit,PUnit.unit))).val) c
  simp only [coefficient_comp,left_any ω hω hn,right_any ω hω hn] at hc
  change (1:k) * ((kappa ω g h : k) * 1) = _ * (1:k) at hc
  simpa only [one_mul,mul_one] using hc.symm

local notation "T" => unitTriple ω hω hn

set_option maxHeartbeats 1200000 in
/-- Entry of the actual twice-bent merge in the chosen bidual coordinates. -/
theorem doubleTurn_merge (g h : Sˣ) :
    letI := monoidal ω hω hn
    ((Pivotal.PairedTriple.map ((T g).tensor (T h)) (T (g*h)) (M (g:S) (h:S)))
      (PUnit.unit,PUnit.unit) PUnit.unit).val = (kappa ω g h / kappa ω h⁻¹ g⁻¹ : kˣ).val := by
  letI := monoidal ω hω hn
  letI (s : S) : Unique (L s).ι := inferInstanceAs (Unique PUnit)
  letI : Unique (𝟙_ V).ι := inferInstanceAs (Unique PUnit)
  letI (X Y : V) [Unique X.ι] [Unique Y.ι] : Unique (X⊗Y).ι :=
    { default := (default,default), uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  let p := D (g*h)⁻¹
  let q := Pivotal.nested (D h⁻¹) (D g⁻¹)
  let a := Pivotal.mate (Pivotal.nested (D g) (D h)) (D (g*h)) (M (g:S) (h:S))
  let b := Pivotal.mate p q a
  have c : q.coevaluation' ≫ (L (↑h⁻¹:S) ⊗ L (↑g⁻¹:S)) ◁ b =
      p.coevaluation' ≫ a ▷ L (↑(g*h)⁻¹⁻¹:S) :=
    @coevaluation_comp_rightAdjointMate V _ _ _ _ {rightDual := _, exact := p}
      {rightDual := _, exact := q} a
  have hc := congrArg (fun f => (f PUnit.unit ((PUnit.unit,PUnit.unit),PUnit.unit)).val) c
  simp only [coefficient_comp,left_any ω hω hn,right_any ω hω hn] at hc
  change ((Pivotal.nested (D h⁻¹) (D g⁻¹)).coevaluation' PUnit.unit _).val *
    (b (PUnit.unit,PUnit.unit) PUnit.unit).val = (1:k) * (a PUnit.unit (PUnit.unit,PUnit.unit)).val at hc
  have hc' := (congrArg (fun z : k => z * (b (PUnit.unit,PUnit.unit) PUnit.unit).val)
    (nestedCup_entry ω hω hn h⁻¹ g⁻¹)).symm.trans hc
  rw [one_mul,show a = _ from turnedMerge ω hω hn g h] at hc'
  change (kappa ω h⁻¹ g⁻¹ : k) * (b (PUnit.unit,PUnit.unit) PUnit.unit).val = (kappa ω g h : k) * 1 at hc'
  rw [mul_one] at hc'
  rw [Units.val_div_eq_div_val]
  apply (eq_div_iff (Units.ne_zero _)).mpr
  exact (mul_comm ..).trans hc'

/-- The tensor-coherence test on each homogeneous fusion vertex. -/
theorem merge_pivot (g h : Sˣ) :
    letI := monoidal ω hω hn
    ((pivotComponent ω g).hom ⊗ (pivotComponent ω h).hom) ≫
      Pivotal.PairedTriple.map ((T g).tensor (T h)) (T (g*h)) (M (g:S) (h:S)) =
    M (g:S) (h:S) ≫ (pivotComponent ω (g*h)).hom := by
  letI := monoidal ω hω hn
  letI (s : S) : Unique (L s).ι := inferInstanceAs (Unique PUnit)
  letI (X Y : V) [Unique X.ι] [Unique Y.ι] : Unique (X⊗Y).ι :=
    { default := (default,default), uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  apply Mat_.hom_ext; rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩; apply Subtype.ext
  rw [coefficient_comp,coefficient_comp]
  change ((↑((epsilon ω g)⁻¹) : k) * (↑((epsilon ω h)⁻¹) : k)) *
      ((Pivotal.PairedTriple.map ((T g).tensor (T h)) (T (g*h)) (M (g:S) (h:S))) (PUnit.unit,PUnit.unit) PUnit.unit).val =
      1 * (↑((epsilon ω (g*h))⁻¹) : k)
  rw [doubleTurn_merge ω hω hn g h,kappa_double ω hω hn]
  simp only [Units.val_div_eq_div_val,Units.val_inv_eq_inv_val,Units.val_mul,one_mul]
  field_simp

end
end TYSemigroups.BlackGraded.Duality
