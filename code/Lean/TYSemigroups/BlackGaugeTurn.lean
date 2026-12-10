import TYSemigroups.BlackGaugeSumDuals
import TYSemigroups.DualPairMates

/-! Turning the normalized black merge in the graded matrix category.
The nested cup uses the actual associator and the chosen cups. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Duality
noncomputable section
theorem nestedCup_explicit {C : Type*} [Category C] [MonoidalCategory C]
    {G G' H H' : C} (p : ExactPairing G G') (q : ExactPairing H H') :
    (Pivotal.nested p q).coevaluation' =
      p.coevaluation' ≫ (ρ_ G).inv ▷ G' ≫ (G ◁ q.coevaluation') ▷ G' ≫
      (α_ G (H ⊗ H') G').hom ≫ G ◁ (α_ H H' G').hom ≫ (α_ G H (H' ⊗ G')).inv := by
  dsimp only [Pivotal.nested, tensorExactPairing, ExactPairing.coevaluation]
  monoidal

variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
  (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
local notation "U" => Line.unitData ω hω hn
local notation "V" => Space S k
local notation "L" => Gauge.single (k := k)

def kappa (g h : Sˣ) : kˣ := ω h ↑h⁻¹ ↑g⁻¹ / ω g h ↑(g*h)⁻¹


include hω hn in
/-- The two turning coefficients give the tensor compatibility of ε⁻¹
in Proposition 2F.6. -/
theorem kappa_double (g h : Sˣ) :
    kappa ω g h / kappa ω h⁻¹ g⁻¹ = epsilon ω g * epsilon ω h / epsilon ω (g*h) := by
  let α (x y z : Sˣ) := ω x y z
  have H : BlackCocycle.IsCocycle α := fun a b c d => hω a b c d
  have h₁ := congrArg Additive.ofMul (H g h (g*h)⁻¹ (g*h))
  have h₂ := congrArg Additive.ofMul (H g g⁻¹ g h)
  have h₃ := congrArg Additive.ofMul (H h h⁻¹ g⁻¹ (g*h))
  have ha : ∀ y z, α 1 y z = 1 := fun _ _ => hn.1 _ _
  have hb : ∀ x z, α x 1 z = 1 := fun _ _ => hn.2.1 _ _
  have hc : ∀ x y, α x y 1 = 1 := fun _ _ => hn.2.2 _ _
  change (α h h⁻¹ g⁻¹ / α g h (g*h)⁻¹) / (α g⁻¹ (g⁻¹)⁻¹ (h⁻¹)⁻¹ / α h⁻¹ g⁻¹ (h⁻¹*g⁻¹)⁻¹) =
    α g g⁻¹ g * α h h⁻¹ h / α (g*h) (g*h)⁻¹ (g*h)
  apply Additive.ofMul.injective
  have z₁ : h*(g*h)⁻¹ = g⁻¹ := by simp [mul_inv_rev, ← mul_assoc]
  have z₂ : g⁻¹*(g*h) = h := by simp [mul_inv_rev, ← mul_assoc]
  have z₃ : h⁻¹*g⁻¹ = (g*h)⁻¹ := by simp [mul_inv_rev, ← mul_assoc]
  simp only [z₁, z₂, z₃, inv_inv, inv_mul_cancel, mul_inv_cancel, ha,hb,hc, ofMul_mul,
    ofMul_one, ofMul_div] at h₁ h₂ h₃ ⊢
  linear_combination (norm := abel) -h₁-h₂+h₃

/-- Multiplicity-one merging vertex on the two homogeneous summands. -/
def merge (g h : S) : letI := monoidal ω hω hn; L g ⊗ L h ⟶ L (g*h) := by
  letI := monoidal ω hω hn
  exact fun _ _ => 𝟙 _

/-- Splitting the inverse product into its reversed dual factors. -/
def reverseSplit (g h : Sˣ) :
    letI := monoidal ω hω hn
    L (↑(g*h)⁻¹ : S) ⟶ L (↑h⁻¹ : S) ⊗ L (↑g⁻¹ : S) := by
  letI := monoidal ω hω hn
  exact fun _ _ => (Line.unitIso (by change (↑(g*h)⁻¹ : S) = ↑h⁻¹ * ↑g⁻¹; simp) 1).hom

omit [Monoid S] in
theorem coefficient_comp {X Y Z : V} [Unique Y.ι] (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : X.ι) (l : Z.ι) :
    ((f ≫ g) i l).val = (f i default).val * (g default l).val :=
  Gauge.comp_entry f g _ _ _

private theorem left_entry {Y Z : V} (X : V) (f : Y ⟶ Z) (i : X.ι) (a : Y.ι) (b : Z.ι) :
    letI := monoidal ω hω hn
    ((X ◁ f) (i,a) (i,b)).val = (f a b).val := by
  change ((𝟙 X) i i).val * (f a b).val = _
  simp
private theorem right_entry {X Y : V} (f : X ⟶ Y) (Z : V) (i : X.ι) (j : Y.ι) (a : Z.ι) :
    letI := monoidal ω hω hn
    ((f ▷ Z) (i,a) (j,a)).val = (f i j).val := by
  change (f i j).val * ((𝟙 Z) a a).val = _
  simp
private theorem assoc_entry (X Y Z : V) (i : X.ι) (j : Y.ι) (a : Z.ι) :
    letI := monoidal ω hω hn
    ((α_ X Y Z).hom ((i,j),a) (i,(j,a))).val = (ω (X.X i).degree (Y.X j).degree (Z.X a).degree : k) := by
  change (((Semigroupal.MatTensor.associator (Line.semigroupal ω hω) X Y Z).hom) _ _).val = _
  simp [Semigroupal.MatTensor.associator, Diagram.permuteIso, Diagram.permuteMap, Equiv.prodAssoc, Line.semigroupal, Line.unitIso]
  split_ifs with h
  · rfl
  · exact (h rfl).elim
private theorem assoc_inv_entry (X Y Z : V) (i : X.ι) (j : Y.ι) (a : Z.ι) :
    letI := monoidal ω hω hn
    ((α_ X Y Z).inv (i,(j,a)) ((i,j),a)).val = (ω (X.X i).degree (Y.X j).degree (Z.X a).degree : k)⁻¹ := by
  change (((Semigroupal.MatTensor.associator (Line.semigroupal ω hω) X Y Z).inv) _ _).val = _
  simp [Semigroupal.MatTensor.associator, Diagram.permuteIso, Diagram.permuteMap, Equiv.prodAssoc, Line.semigroupal, Line.unitIso]
private theorem runit_inv_entry (X : V) (i : X.ι) :
    letI := monoidal ω hω hn
    ((ρ_ X).inv i (i,PUnit.unit)).val = 1 := by
  change (((U).sumRight X).inv _ _).val = _
  simp [Semigroupal.UnitData.sumRight, Diagram.permuteIso, Diagram.permuteMap, Equiv.prodPUnit, Equiv.punitProd, Equiv.prodComm, Prod.swap, Line.unitData, Line.unitIso]

theorem left_any {Y Z : V} (X : V) [Unique X.ι] (f : Y ⟶ Z) :
    letI := monoidal ω hω hn
    ∀ (a : (X⊗Y).ι) (b : (X⊗Z).ι), ((X ◁ f) a b).val = (f a.2 b.2).val := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  obtain rfl : i = j := Subsingleton.elim _ _
  exact left_entry ω hω hn _ _ _ _ _
theorem right_any {X Y : V} (f : X ⟶ Y) (Z : V) [Unique Z.ι] :
    letI := monoidal ω hω hn
    ∀ (a : (X⊗Z).ι) (b : (Y⊗Z).ι), ((f ▷ Z) a b).val = (f a.1 b.1).val := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  obtain rfl : a = b := Subsingleton.elim _ _
  exact right_entry ω hω hn _ _ _ _ _
theorem assoc_any (X Y Z : V) [Unique X.ι] [Unique Y.ι] [Unique Z.ι] :
    letI := monoidal ω hω hn
    ∀ (a : ((X⊗Y)⊗Z).ι) (b : (X⊗(Y⊗Z)).ι), ((α_ X Y Z).hom a b).val =
      (ω (X.X a.1.1).degree (Y.X a.1.2).degree (Z.X a.2).degree : k) := by
  rintro ⟨⟨i,j⟩,l⟩ ⟨i',j',l'⟩
  obtain rfl : i = i' := Subsingleton.elim _ _
  obtain rfl : j = j' := Subsingleton.elim _ _
  obtain rfl : l = l' := Subsingleton.elim _ _
  exact assoc_entry ω hω hn _ _ _ _ _ _
theorem assoc_inv_any (X Y Z : V) [Unique X.ι] [Unique Y.ι] [Unique Z.ι] :
    letI := monoidal ω hω hn
    ∀ (a : (X⊗(Y⊗Z)).ι) (b : ((X⊗Y)⊗Z).ι), ((α_ X Y Z).inv a b).val =
      (ω (X.X a.1).degree (Y.X a.2.1).degree (Z.X a.2.2).degree : k)⁻¹ := by
  rintro ⟨i,j,l⟩ ⟨⟨i',j'⟩,l'⟩
  obtain rfl : i = i' := Subsingleton.elim _ _
  obtain rfl : j = j' := Subsingleton.elim _ _
  obtain rfl : l = l' := Subsingleton.elim _ _
  exact assoc_inv_entry ω hω hn _ _ _ _ _ _
theorem runit_any (X : V) [Unique X.ι] :
    letI := monoidal ω hω hn
    ∀ (a : X.ι) (b : (X ⊗ 𝟙_ V).ι), ((ρ_ X).inv a b).val = 1 := by
  rintro i ⟨j,⟨⟩⟩
  obtain rfl : i = j := Subsingleton.elim _ _
  exact runit_inv_entry ω hω hn _ _

set_option maxHeartbeats 1200000 in
theorem turnedMerge (g h : Sˣ) :
    letI := monoidal ω hω hn
    Pivotal.mate (Pivotal.nested (exactPair ω hω hn g) (exactPair ω hω hn h))
      (exactPair ω hω hn (g*h)) (merge ω hω hn (g:S) (h:S)) =
      (kappa ω g h : k) • reverseSplit ω hω hn g h := by
  letI := monoidal ω hω hn
  let p := Pivotal.nested (exactPair ω hω hn g) (exactPair ω hω hn h)
  let q := exactPair ω hω hn (g*h)
  let f := merge ω hω hn (g:S) (h:S)
  let v := Pivotal.mate p q f
  have hh : q.coevaluation' ≫ L (↑(g*h):S) ◁ v =
      p.coevaluation' ≫ f ▷ (L (↑h⁻¹ : S) ⊗ L (↑g⁻¹ : S)) :=
    @coevaluation_comp_rightAdjointMate V _ _ _ _ {rightDual := _, exact := p}
      {rightDual := _, exact := q} f
  rw [show p.coevaluation' = _ from nestedCup_explicit (exactPair ω hω hn g) (exactPair ω hω hn h)] at hh
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟨⟩,⟨⟩⟩
  apply Subtype.ext
  have cp (x : Sˣ) : (exactPair ω hω hn x).coevaluation' = cup ω hω hn x := rfl
  rw [show q.coevaluation' = cup ω hω hn (g*h) from rfl, cp, cp] at hh
  have hh' : _ := congrArg (fun a => (a PUnit.unit (PUnit.unit,(PUnit.unit,PUnit.unit))).val) hh
  change (v _ _).val = (kappa ω g h : k) * ((reverseSplit ω hω hn g h) _ _).val
  letI (s : S) : Unique (L s).ι := inferInstanceAs (Unique PUnit)
  letI : Unique (𝟙_ V).ι := inferInstanceAs (Unique PUnit)
  letI (X Y : V) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι :=
    { default := (default,default), uniq := fun z => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  simp only [coefficient_comp, left_any ω hω hn, right_any ω hω hn, assoc_any ω hω hn,
    assoc_inv_any ω hω hn, runit_any ω hω hn] at hh'
  have dh (x y : S) (i : (L x ⊗ L y).ι) : ((L x ⊗ L y).X i).degree = x*y := rfl
  simpa [dh, cup, merge, f, reverseSplit, kappa, div_eq_mul_inv, hn.2.1, Line.unitIso] using hh'
/-- The component specified for a homogeneous unit in Proposition 2F.6. -/
def pivotComponent (g : Sˣ) : L (g:S) ≅ L (↑g⁻¹⁻¹ : S) :=
  (Mat_.embedding (Line S k)).mapIso (Line.unitIso (by change (g:S) = (↑g⁻¹⁻¹:S); simp) (epsilon ω g)⁻¹)

/-- Closing the identity on a homogeneous unit from either side gives the
identity of the tensor unit. These closures use the same exact pairings
as the snake identities. -/
theorem unitLine_closures (g : Sˣ) :
    letI := monoidal ω hω hn
    ((exactPair ω hω hn g).coevaluation' ≫ (pivotComponent ω g).hom ▷ L (↑g⁻¹ : S) ≫
        (exactPair ω hω hn g⁻¹).evaluation' = 𝟙 (𝟙_ V)) ∧
    ((exactPair ω hω hn g⁻¹).coevaluation' ≫ L (↑g⁻¹ : S) ◁ (pivotComponent ω g).inv ≫
        (exactPair ω hω hn g).evaluation' = 𝟙 (𝟙_ V)) := by
  letI := monoidal ω hω hn
  letI (s : S) : Unique (L s).ι := inferInstanceAs (Unique PUnit)
  letI (X Y : V) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι :=
    { default := (default,default), uniq := fun z => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  have E (x : Sˣ) : (exactPair ω hω hn x).evaluation' = cap ω hω hn x := rfl
  have C (x : Sˣ) : (exactPair ω hω hn x).coevaluation' = cup ω hω hn x := rfl
  constructor <;> apply Mat_.hom_ext <;> rintro ⟨⟩ ⟨⟩ <;> apply Subtype.ext <;>
    simp only [E, C, coefficient_comp, left_any ω hω hn, right_any ω hω hn, Mat_.id_apply_self,
      Line.scalar_id] <;>
    simp [pivotComponent, cup, cap, Mat_.embedding, Line.unitIso, epsilon_inv ω hω hn]

end
end TYSemigroups.BlackGraded.Duality
