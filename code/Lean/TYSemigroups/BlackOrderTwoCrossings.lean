import TYSemigroups.BlackDiagramBraidings
import TYSemigroups.BlackOrderTwoPowers
import TYSemigroups.BlackGaugeDuality

/-! # Crossings in both order-two monoids (Example 2F.11)
Their common coefficient is read from the actual fusion/splitting crossing.
The possible values distinguish the cyclic group from the idempotent monoid. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Powers.OrderTwo
open BlackGraded.Crossings
noncomputable section
open scoped Classical
variable {k : Type*} [Field k]
private theorem gcases (a : G) : a=1 ∨ a=g := by
  change a.toAdd=0 ∨ a.toAdd=1; exact (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) _
private theorem gne : (1:G) ≠ g := by change (0:ZMod 2) ≠ 1; decide
private theorem gg : g*g=1 := by change (1:ZMod 2)+1=0; decide

variable (ω : G → G → G → kˣ) (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)
include hω hn in
theorem group_parameter_sq : (ω g g g)^2=1 := by
  simpa [gg,hn.1,hn.2.1,hn.2.2,pow_two] using hω g g g g

include hn in
theorem group_crossing_square (D : Data ω) : (D.b g g)^2 = ω g g g := by
  have h := D.first g g g
  simp only [gg,(at_unit D hn g).2] at h
  apply Additive.ofMul.injective
  have e := congrArg Additive.ofMul h
  simp only [ofMul_pow,ofMul_one,ofMul_mul,ofMul_div] at e ⊢
  abel_nf at e ⊢
  linear_combination (norm := abel) -e

private def groupData (q : {x : kˣ // x^2=ω g g g}) : Data ω := by
  let b (x y : G) : kˣ := if x=g ∧ y=g then q.val else 1
  have sq : q.val*q.val=ω g g g := by simpa [pow_two] using q.property
  have ll : ω g g g * ω g g g=1 := by simpa [pow_two] using group_parameter_sq ω hω hn
  refine ⟨b,mul_comm,?_,?_⟩ <;> intro x y z <;> obtain rfl|rfl := gcases x <;>
    obtain rfl|rfl := gcases y <;> obtain rfl|rfl := gcases z <;>
    simp [b,gne,gg,hn.1,hn.2.1,hn.2.2,sq,ll]

def groupCoefficientEquiv : Data ω ≃ {x : kˣ // x^2=ω g g g} where
  toFun D := ⟨D.b g g,group_crossing_square ω hn D⟩
  invFun := groupData ω hω hn
  right_inv _ := Subtype.ext (by simp [groupData])
  left_inv D := by
    apply Data.ext; funext x y
    obtain rfl|rfl := gcases x <;> obtain rfl|rfl := gcases y <;>
      simp [groupData,gne,(at_unit D hn _).1,(at_unit D hn _).2]

/-- All crossings on the actual additive diagram category in the cyclic case. -/
def groupDiagramCrossings :
    ((BlackPresentation.Weighted.wordCategory ω hω).onSums (BlackPresentation.Weighted.tensorBiadditive ω hω)).Braiding ≃
      {q : kˣ // q^2 = ω g g g} :=
  (BlackPresentation.additiveBraidingEquiv ω hω).trans (groupCoefficientEquiv ω hω hn)

include hn in
theorem cyclic_crossing (c : (BlackPresentation.Weighted.wordCategory ω hω).Braiding) :
    ∃ q : kˣ, q^2 = ω g g g ∧
      (c.app (BlackPresentation.oneStrand ω hω g) (BlackPresentation.oneStrand ω hω g)).hom =
        (q : k) • BlackPresentation.Weighted.diagram ω (BlackPresentation.crossingPath (r:=g) (s:=g) rfl) := by
  let D := BlackPresentation.wordBraidingEquiv ω hω c
  exact ⟨D.b g g,group_crossing_square ω hn D,BlackPresentation.crossing_fuse_split ω hω c g g⟩

theorem cyclic_self_dual :
    letI := BlackGraded.monoidal ω hω hn
    Nonempty (ExactPairing (Gauge.single (k:=k) g) (Gauge.single g)) := by
  let u : Gˣ := ⟨g,g,gg,gg⟩
  exact ⟨Duality.exactPair ω hω hn u⟩

private theorem ecases (x : E) : x=1 ∨ x=e := by cases x with
  | none => exact Or.inl rfl
  | some a => cases a; exact Or.inr rfl

variable (η : E → E → E → kˣ) (hη : BlackCocycle.IsCocycle η) (he : BlackCocycle.Normalized η)

include hη he in
theorem idempotent_cocycle (a b c : E) : η a b c=1 := by
  have h := hη e e e e
  change η e e e * η e e e * η e e e = η e e e * η e e e at h
  have hu : η e e e=1 := (mul_left_cancel (show (η e e e*η e e e)*1=(η e e e*η e e e)*η e e e by simpa using h.symm)).symm
  obtain rfl|rfl := ecases a <;> obtain rfl|rfl := ecases b <;> obtain rfl|rfl := ecases c <;>
    simp [he.1,he.2.1,he.2.2,hu]

include hη he in
theorem idempotent_crossing_entry (D : Data η) (x y : E) : D.b x y=1 := by
  obtain rfl|rfl := ecases x
  · exact (at_unit D he y).1
  obtain rfl|rfl := ecases y
  · exact (at_unit D he e).2
  have h := D.first e e e
  simp only [idempotent_cocycle η hη he,mul_one,div_one] at h
  change D.b e e = D.b e e * D.b e e at h
  exact mul_left_cancel (show D.b e e * D.b e e=D.b e e * 1 by simpa using h.symm)

def idempotentDataUnique : Unique (Data η) where
  default := {
    b _ _ := 1
    comm x y := by obtain rfl|rfl := ecases x <;> obtain rfl|rfl := ecases y <;> rfl
    first x y z := by simp [idempotent_cocycle η hη he]
    second x y z := by simp [idempotent_cocycle η hη he] }
  uniq D := by
    apply Data.ext; funext x y; exact idempotent_crossing_entry η hη he D x y

/-- Exactly one diagram braiding, although the idempotent strand has no dual. -/
def idempotentDiagramCrossings :
    Unique (((BlackPresentation.Weighted.wordCategory η hη).onSums
      (BlackPresentation.Weighted.tensorBiadditive η hη)).Braiding) := by
  letI := idempotentDataUnique η hη he
  exact (BlackPresentation.additiveBraidingEquiv η hη).unique

include he in
theorem idempotent_symmetric (c : (BlackGraded.semigroupal η hη).Braiding) :
    ∀ X Y, (c.app X Y).hom ≫ (c.app Y X).hom = 𝟙 _ :=
  (graded_symmetric_iff η hη c).mpr (fun _ _ => by simp [idempotent_crossing_entry η hη he])

include he in
theorem idempotent_crossing (c : (BlackPresentation.Weighted.wordCategory η hη).Braiding) :
    (c.app (BlackPresentation.oneStrand η hη e) (BlackPresentation.oneStrand η hη e)).hom =
      BlackPresentation.Weighted.diagram η (BlackPresentation.crossingPath (r:=e) (s:=e) rfl) := by
  apply (BlackPresentation.crossing_fuse_split η hη c e e).trans
  simp [idempotent_crossing_entry η hη he]

include he in
theorem idempotent_diagram_symmetric (c : ((BlackPresentation.Weighted.wordCategory η hη).onSums
    (BlackPresentation.Weighted.tensorBiadditive η hη)).Braiding) :
    ∀ X Y, (c.app X Y).hom ≫ (c.app Y X).hom = 𝟙 _ := by
  let P := (BlackPresentation.Weighted.wordCategory η hη).onSums (BlackPresentation.Weighted.tensorBiadditive η hη)
  let rev : P.Braiding := ⟨c.toCrossing.reverse,c.reverse_hexagon,c.hexagon⟩
  letI := idempotentDiagramCrossings η hη he
  have eq : c = rev := Subsingleton.elim _ _
  intro X Y
  have hx : (c.app X Y).hom = (c.app Y X).inv := congrArg (fun f : P.Braiding => (f.app X Y).hom) eq
  rw [hx,Iso.inv_hom_id]

theorem idempotent_no_dual (Y : Space E k) :
    letI := BlackGraded.monoidal η hη he
    IsEmpty (ExactPairing (Gauge.single e) Y) ∧ IsEmpty (ExactPairing Y (Gauge.single e)) := by
  apply Duality.nonunit_no_pairing η hη he
  rintro ⟨u,hu⟩
  have eq := u.mul_inv
  rw [hu] at eq
  obtain h|h := ecases (↑u⁻¹:E) <;> rw [h] at eq <;> exact Option.noConfusion eq

end
end TYSemigroups.BlackGraded.Powers.OrderTwo
