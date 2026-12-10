import TYSemigroups.BlackEvaluationWeights
import TYSemigroups.BlackPresentationComb
/-! # The black tensor comparison in comb coordinates -/
namespace TYSemigroups.BlackPresentation.Weighted
variable {S H : Type*} [Semigroup S] [CommGroup H]
variable (ω : S → S → S → H)

def combWeight (p : Option S) : S → List S → H
  | _, [] => 1
  | a, b :: xs => atSite ω p a b * combWeight p (a*b) xs

def join (p : S) (w : Word S) := combWeight ω (some p) w.head w.tail

theorem combWeight_none (a : S) (xs : List S) : combWeight ω none a xs = 1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b l ih => simp [combWeight, atSite, ih]

theorem combWeight_pre (hω : BlackCocycle.IsCocycle ω) (x : Option S) (a b : S) (xs : List S) :
    combWeight ω x a (b::xs) * combWeight ω (some a) b xs =
      atSite ω x a ((⟨b,xs⟩ : Word S).prod) * combWeight ω (some (advance x a)) b xs := by
  induction xs generalizing a b x with
  | nil => simp [combWeight,Word.prod]
  | cons c l ih =>
    have h := ih x a (b*c)
    simp only [combWeight] at h ⊢
    have h₁ := site_assoc ω hω x a b c
    have hp : (⟨b,c::l⟩ : Word S).prod = (⟨b*c,l⟩ : Word S).prod := rfl
    rw [hp]
    apply Additive.ofMul.injective
    have h' := congrArg Additive.ofMul h
    have h₁' := congrArg Additive.ofMul h₁
    rw [mul_assoc a b c]
    simp only [ofMul_mul, atSite] at h₁' h' ⊢
    linear_combination (norm := abel) h' + h₁'

theorem join_coherence (hω : BlackCocycle.IsCocycle ω) (p : S) (v w : Word S) :
    join ω p (v.join w) * join ω v.prod w =
      ω p v.prod w.prod * join ω p v * join ω (p*v.prod) w := by
  rcases v with ⟨a,l⟩
  induction l generalizing a with
  | nil =>
    rcases w with ⟨b,ys⟩
    simpa [Word.join,Word.prod,join,combWeight,atSite,advance] using combWeight_pre ω hω (some p) a b ys
  | cons b l ih =>
    have h := ih (a*b)
    have f : (⟨a,b::l⟩ : Word S).prod = (⟨a*b,l⟩ : Word S).prod := rfl
    simp only [f]
    change (ω p a b * join ω p ((⟨a*b,l⟩ : Word S).join w)) * _ = _ * (ω p a b * join ω p ⟨a*b,l⟩) * _
    calc
      _ = ω p a b * (join ω p ((⟨a*b,l⟩ : Word S).join w) * join ω (⟨a*b,l⟩ : Word S).prod w) := mul_assoc ..
      _ = _ := by rw [h]; ac_rfl

def relative (x : Option S) (U : Word S) := combWeight ω x U.head U.tail

/-- Prefixing a merge changes its weight by the ratio of the two boundary
comb coefficients. Coherence is needed even when the vertex is internal. -/
theorem merge_change (hω : BlackCocycle.IsCocycle ω) {U V : Word S} (m : Merge U V) (x : Option S) :
    mergeWeight ω m x * relative ω x V = mergeWeight ω m none * relative ω x U := by
  induction m generalizing x with
  | first a b z => simp [mergeWeight,relative,combWeight,atSite]
  | @under U V a m ih =>
    have p := combWeight_pre ω hω x a U.head U.tail
    have q := combWeight_pre ω hω x a V.head V.tail
    have r := ih (some (advance x a))
    have s := ih (some a)
    change mergeWeight ω m (some (advance x a)) * relative ω x (V.pre a) =
      mergeWeight ω m (some a) * relative ω x (U.pre a)
    change relative ω x (U.pre a) * relative ω (some a) U =
      atSite ω x a U.prod * relative ω (some (advance x a)) U at p
    change relative ω x (V.pre a) * relative ω (some a) V =
      atSite ω x a V.prod * relative ω (some (advance x a)) V at q
    rw [m.prod_eq] at p
    apply Additive.ofMul.injective
    have hp := congrArg Additive.ofMul p
    have hq := congrArg Additive.ofMul q
    have hr := congrArg Additive.ofMul r
    have hs := congrArg Additive.ofMul s
    simp only [ofMul_mul] at hp hq hr hs ⊢
    linear_combination (norm := abel) hr - hs + hq - hp

theorem walk_change (hω : BlackCocycle.IsCocycle ω) {U V : Word S} (f : Walk U V) (x : Option S) :
    weight ω x f * relative ω x V = weight ω none f * relative ω x U := by
  induction f with
  | nil => simp [weight]
  | @cons U V W e f ih =>
    have he : edgeWeight ω x e * relative ω x V = edgeWeight ω none e * relative ω x U := by
      cases e with
      | down m => exact merge_change ω hω m x
      | up m =>
        dsimp [edgeWeight]
        have hm := congrArg Additive.ofMul (merge_change ω hω m x)
        apply Additive.ofMul.injective
        simp only [ofMul_mul,ofMul_inv] at hm ⊢
        linear_combination (norm := abel) -hm
    dsimp only [weight]
    have hm := congrArg Additive.ofMul he
    have hn := congrArg Additive.ofMul ih
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at hm hn ⊢
    linear_combination (norm := abel) hm + hn
end TYSemigroups.BlackPresentation.Weighted
