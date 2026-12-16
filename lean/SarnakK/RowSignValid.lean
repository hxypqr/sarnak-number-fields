module

public import SarnakK.RowSignEnlarge

/-!
# Initial weighted comparisons from local two-step polynomial data
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


def initialCost (k : ℕ) (C B F T : ℝ) : ℝ :=
  (1+C*(C+B)) + F*T*(C^2)^k*(1+C*(C+B))^k

theorem initialCost_one {C B F T : ℝ} (hc : 1 ≤ C) (hb : 1 ≤ B) (hf : 0 < F) (ht : 1 ≤ T)
    (k : ℕ) : 1 ≤ initialCost k C B F T :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

def NearGraph (A : Stage e r) (G : Arcs I P) (Q B : ℝ) : Prop :=
  ∀ a ∈ G, ‖timeMul e a.2.2.val (rawTime e a.1.1.val) -
    timeMul e a.1.2.val (rawTime e a.2.1.val)‖ ≤ B*Q*A.h

private theorem control_of_left {σ : Type} {f g : σ → ℝ} {u : σ → (Fin r → ℝ) × ℝ}
    {J₀ T : ℝ} (hj : 1 ≤ J₀) (ht : 0 ≤ T) (hf : ∀ x, 1 ≤ f x) (hg : ∀ x, 1 ≤ g x)
    (hfg : ∀ x, g x ≤ J₀ * f x) (hgf : ∀ x, f x ≤ J₀ * g x)
    (h : ∀ x, ‖u x‖ ≤ T * (f x)^k) : Control f g u (J₀ + T*J₀^k) k := by
  have hj' : J₀ ≤ J₀+T*J₀^k := le_add_of_nonneg_right (by positivity)
  have ht' : T*J₀^k ≤ J₀+T*J₀^k := le_add_of_nonneg_left (zero_le_one.trans hj)
  refine ⟨hj.trans hj',hf,hg,fun x => (hfg x).trans (mul_le_mul_of_nonneg_right hj'
    (zero_le_one.trans (hf x))),fun x => (hgf x).trans (mul_le_mul_of_nonneg_right hj'
    (zero_le_one.trans (hg x))),?_,?_⟩
  · exact fun x => (h x).trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right ht (one_le_pow₀ hj)).trans ht')
      (pow_nonneg (zero_le_one.trans (hf x)) _))
  intro x
  refine (h x).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (hf x)) (hgf x) _) ht).trans ?_)
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht' (pow_nonneg (zero_le_one.trans (hg x)) _)

theorem local_valid (e : Coordinates K) (k : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ {r : ℕ} {A : Stage e r}, A.d+A.d = k →
      ∀ {I P : Finset (𝓞 K)} {G : Arcs I P} {W : EdgeBook e r I P} {z : 𝓞 K → PolyR}
        {Q C B H T : ℝ}, Band e P Q C → 1 ≤ B → NearGraph A G Q B →
      Model A I z H → LocalBook W A G T → W.Valid A G (initialCost k C B F T) k := by
  obtain ⟨F,hF,h⟩ := enlarge_poly e k
  refine ⟨F,hF,?_⟩
  intro r A hk I P G W z Q C B H T b hB near hm hw a ha
  have hp := hw.poly hm a ha
  rw [hk] at hp
  have hc := b.one
  have ht := hw.one
  have hn := near a ha
  refine ⟨hw.comparison a ha,?_⟩
  apply control_of_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    (A.weight_one _ _) (A.weight_one _ _)
    (A.weight_transfer _ _ _ _ b.positive b.one hB (b.lower _ a.1.2.property)
      (b.expand _ a.2.2.property) hn)
    (A.weight_transfer _ _ _ _ b.positive b.one hB (b.lower _ a.2.2.property)
      (b.expand _ a.1.2.property) (by rwa [norm_sub_rev]))
  intro t
  have hb {f : V → ℝ} := h (A := A) b a.1.1.val _ a.1.2.property (zero_le_one.trans ht) (f := f)
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  have _hw := A.weight_one a.1.1.val a.1.2.val t
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,
    hb hp.2 (fun v hv => (hw.small a ha v hv).2) t⟩
  intro i
  rw [Real.norm_eq_abs]
  exact hb (hp.1 i) (fun v hv => (Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm _ i).trans (hw.small a ha v hv).1)) t

end SarnakK.SimLift
