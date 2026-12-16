module

public import SarnakK.MixedKIntegral
public import SarnakK.RowSignPolyPair

/-!
# Dilation and integral horizontal translations of a two-step comparison

Both right translations enter the new right factor. Their central
contribution is retained by multiplying in the two-step law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical
open SimLift TwoStep ColourMatrix

variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "D" => (ι → ℝ)
local notation "G" => ((Fin r → ℝ) × ℝ)


open MvPolynomial

def amplify (b : ℕ) (g : G) : G := ((b:ℝ) • g.1,(b:ℝ)^2*g.2)

theorem amplify_one (g : G) : amplify 1 g = g := by simp [amplify]

theorem amplify_mul (L : SkewLaw r) (b : ℕ) (g h : G) :
    amplify b (mul L.B g h) = mul L.B (amplify b g) (amplify b h) := by
  apply Prod.ext
  · exact smul_add (b:ℝ) _ _
  simp only [amplify,TwoStep.mul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

def shiftPoint (L : SkewLaw r) (b : ℕ) (p : U) (g : G) : G :=
  mul L.B (amplify b g) (inverse (p,0))

theorem shiftPoint_fst (L : SkewLaw r) (b : ℕ) (p : U) (g : G) :
    (shiftPoint L b p g).1 = (b:ℝ) • g.1 - p := (sub_eq_add_neg ..).symm

theorem shiftPoint_snd (L : SkewLaw r) (b : ℕ) (p : U) (g : G) :
    (shiftPoint L b p g).2 = (b:ℝ)^2*g.2 - L.B ((b:ℝ) • g.1) p := by
  simp only [shiftPoint,amplify,TwoStep.mul,inverse,neg_zero,add_zero,map_neg,sub_eq_add_neg]

theorem shiftPoint_compare (L : SkewLaw r) (b : ℕ) {g h E R : G}
    (p q : U) (hcmp : g = mul L.B (mul L.B E h) R) :
    shiftPoint L b p g =
      mul L.B (mul L.B (amplify b E) (shiftPoint L b q h))
        (mul L.B (mul L.B (q,0) (amplify b R)) (inverse (p,0))) := by
  rw [hcmp,shiftPoint,amplify_mul,amplify_mul,shiftPoint]
  simp only [TwoStep.assoc]
  rw [TwoStep.cancel_left L.B L.alt]

theorem amplify_small {X : Type} {S : Set X} {B : ℝ} {E : X → (Fin r → ℝ) × ℝ}
    {b : ℕ} (hb : 0 < b) (hE : Small S B E) :
    Small S ((b:ℝ)^2*B) (amplify b ∘ E) := by
  intro t ht
  obtain ⟨hh,hc⟩ := hE t ht
  simp only [Function.comp_apply,amplify,norm_smul,Real.norm_eq_abs,abs_mul,
    Nat.abs_cast,abs_of_nonneg (sq_nonneg (b:ℝ))]
  exact ⟨mul_le_mul (le_self_pow₀ (by exact_mod_cast hb : 1 ≤ (b:ℝ)) (by decide))
    hh (norm_nonneg _) (sq_nonneg _),mul_le_mul_of_nonneg_left hc (sq_nonneg _)⟩

omit [Fintype ι] in
theorem shifted_central {s : ℕ} {g : D → G} {P : D → U}
    (L : SkewLaw r) (b : ℕ)
    (hg : (∀ i, PolyFn s (fun t => (g t).1 i)) ∧ PolyFn s (fun t => (g t).2))
    (hp : ∀ i, IntFn s (fun t => P t i)) :
    PolyFn (s+s) (fun t => (shiftPoint L b (P t) (g t)).2) := by
  have hv (i : Fin r) : PolyFn s (fun t => ((b:ℝ) • (g t).1) i) := by
    simpa only [Pi.smul_apply,smul_eq_mul,zero_add] using
      (PolyFn.const 0 (b:ℝ)).mul (hg.1 i)
  have hp' (i : Fin r) : PolyFn s (fun t => P t i) := by
    obtain ⟨Q,hQ,he⟩ := hp i
    exact ⟨realPoly Q,(realPoly_degree Q).trans hQ,fun t =>
      (he t).trans (realPoly_eval Q t).symm⟩
  simp only [shiftPoint_snd]
  apply PolyFn.sub _ (PolyFn.bilinear L.B (x:=fun t => (b:ℝ) • (g t).1) (y:=P) hv hp')
  exact (PolyFn.const s ((b:ℝ)^2)).mul hg.2

end SarnakK.MixedCentral
