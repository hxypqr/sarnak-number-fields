module

public import SarnakK.PlaneKWDifference
public import SarnakK.PlaneKWNear
public import SarnakK.RowEnclosure

/-!
# The weighted polynomial mean used for Weyl induction

Only differences on a common residue class are controlled. This permits
absorption of a rational polynomial into the weight after each degree drop.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

open ColourMatrix ArchPeriod

def wave (t : ℝ) : ℂ := Circle.exp (2*Real.pi*t)

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Circle.norm_coe _

theorem wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  rw [wave,mul_add,Circle.exp_add,Circle.coe_mul]
  rfl

theorem wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  simp only [wave,mul_sub,Circle.exp_sub,Circle.coe_mul,div_eq_mul_inv,Circle.coe_inv_eq_conj]

theorem wave_lip (a b : ℝ) : ‖wave a-wave b‖ ≤ 2*Real.pi*|a-b| := by
  refine (exp_dist _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]

def signal (e : Coordinates K) (P : MvPolynomial J ℝ) (w : 𝓞 K → ℂ) (x : 𝓞 K) :=
  w x * wave (eval (rawTime e x) P)

def mean (e : Coordinates K) (L : ℕ) (f : 𝓞 K → ℂ) := 𝔼 t ∈ cube e L, f t

structure Slow (e : Coordinates K) (s L D : ℕ) (w : 𝓞 K → ℂ) : Prop where
  bound : ∀ n, ‖w n‖ ≤ 1
  lip : ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ ∀ x y : 𝓞 K,
    ‖rawTime e x‖ ≤ ((s:ℝ)+1)*L → ‖rawTime e y‖ ≤ ((s:ℝ)+1)*L →
    reduceLabel K q x = reduceLabel K q y →
      ‖w x - w y‖ ≤ (D:ℝ)/L * ‖rawTime e x - rawTime e y‖

def Estimate (e : Coordinates K) (s : ℕ) : Prop :=
  ∃ p : ℕ, ∀ᶠ D : ℕ in atTop, ∀ {L : ℕ} {P : MvPolynomial J ℝ} {w : 𝓞 K → ℂ},
    D^p ≤ L → P.totalDegree ≤ s → Slow e s L D w →
    (D:ℝ)⁻¹ < ‖mean e L (signal e P w)‖ → Near s L (D^p) P

variable {e : Coordinates K} {s D L B : ℕ} {w : 𝓞 K → ℂ}

theorem Slow.unit (h : Slow e s L D w) (P : MvPolynomial J ℝ) (x : 𝓞 K) :
    ‖signal e P w x‖ ≤ 1 := by
  rw [signal,norm_mul,wave_norm,mul_one]
  exact h.bound _

theorem product_lip {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d+a*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem Slow.pair (h : Slow e (s+1) L D w) {a b : 𝓞 K}
    (ha : ‖rawTime e a‖ ≤ L) (hb : ‖rawTime e b‖ ≤ L) (hd : 2*D ≤ B) :
    Slow e s L B (fun x => w (x+a) * conj (w (x+b))) := by
  obtain ⟨q,hq,hq',hl⟩ := h.lip
  refine ⟨?_,q,hq,by omega,?_⟩
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.bound _)).trans (h.bound _)
  intro x y hx hy hxy
  have hh (z : 𝓞 K) (hz : ‖rawTime e z‖ ≤ ((s:ℝ)+1)*L) (c : 𝓞 K)
      (hc : ‖rawTime e c‖ ≤ L) : ‖rawTime e (z+c)‖ ≤ (((s+1:ℕ):ℝ)+1)*L := by
    rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add hz hc).trans_eq ?_)
    push_cast
    ring
  have hm (c : 𝓞 K) (hc : ‖rawTime e c‖ ≤ L) :
      ‖w (x+c)-w (y+c)‖ ≤ (D:ℝ)/L * ‖rawTime e x-rawTime e y‖ := by
    have he := hl _ _ (hh x hx c hc) (hh y hy c hc) (by rw [map_add,map_add,hxy])
    simpa only [map_add,add_sub_add_right_eq_sub] using he
  refine (product_lip (h.bound _) (by rw [RCLike.norm_conj]; exact h.bound _)).trans ?_
  rw [← map_sub,RCLike.norm_conj]
  refine (add_le_add (hm _ ha) (hm _ hb)).trans ?_
  rw [← two_mul,← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (by exact_mod_cast hd) (by positivity)) (norm_nonneg _)

end SarnakK.PrimeTransfer.MarkGraph.Weyl
