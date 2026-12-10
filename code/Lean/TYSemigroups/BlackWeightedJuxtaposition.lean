import TYSemigroups.BlackWeightedEquivalence
import TYSemigroups.BlackEvaluationJuxtaposition

/-! # Tensor products compute literal horizontal juxtaposition
The quotient tensor is identified on every pair of raw diagrams. Together with
biadditivity and the spanning generators this determines it on the quotient. -/
open CategoryTheory
namespace TYSemigroups.BlackPresentation.Weighted
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

theorem tensor_diagram (U V A B : Object ω hω)
    (f : Walk U.word V.word) (g : Walk A.word B.word) :
    (wordCategory ω hω).tensorMap (W:=U) (X:=V) (Y:=A) (Z:=B)
      (diagram ω f) (diagram ω g) = diagram ω (f.juxtapose g) := by
  apply (evaluation ω hω).map_injective
  apply Subtype.ext
  rw [evaluation_diagram]
  let F := coordinateFunctor ω hω
  change total k (F.map (horizontal ω hω (U:=U) (U':=V) (V:=A) (V':=B)
    (diagram ω f) (diagram ω g))) = _
  rw [horizontal_map]
  change total k (BlackPresentation.tensorMap ω (F.map (X:=U) (Y:=V) (diagram ω f))
    (F.map (X:=A) (Y:=B) (diagram ω g))) = _
  rw [tensorMap_scalar, juxtapose_weight ω hω, Units.val_mul, Units.val_mul, Units.val_div_eq_div_val]
  change ((evaluation ω hω).map (X:=U) (Y:=V) (diagram ω f)).val *
    ((evaluation ω hω).map (X:=A) (Y:=B) (diagram ω g)).val * _ = _
  rw [evaluation_diagram,evaluation_diagram]
  rfl
end
end TYSemigroups.BlackPresentation.Weighted
