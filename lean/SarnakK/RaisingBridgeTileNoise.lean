module

public import SarnakK.RaisingBridgePrimaryBounds
public import SarnakK.RaisingBridgeVolumes

/-!
# Cost of clipping and sampling on the small-prime scale

The clipped height grows as a fixed power of the index. A cubic
Laplace parameter pays for a polynomial cover of exponent at most
the index. The variance is absorbed by one exponential volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered

variable {P : Finset (𝓞 K)} {A : BallSupply K} {a b B J i u H : ℕ} {X : ℝ}

theorem tile_entropy {r i : ℕ} (hr : r ≤ i) {D : Type} [Fintype D]
    (hd : Fintype.card D ≤ (2^i)^r) :
    Real.log (2*(Fintype.card (D × D):ℝ)) ≤ 3*((i:ℝ)+1)^2 := by
  by_cases h : Fintype.card D = 0
  · simp [h]
    positivity
  have hp : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hv : (Fintype.card D:ℝ) ≤ ((2:ℝ)^i)^i := by
    exact_mod_cast hd.trans (Nat.pow_le_pow_right (by positivity) hr)
  have hlog := Real.log_le_log hp hv
  rw [Real.log_pow,Real.log_pow] at hlog
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu : Real.log (Fintype.card D) ≤ (i:ℝ)*i :=
    hlog.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hl) (Nat.cast_nonneg _))
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hp.ne' hp.ne']
  nlinarith only [hu,hl,Nat.cast_nonneg (α := ℝ) i,sq_nonneg (i:ℝ)]

theorem tile_noise {n d : ℕ} {s V R : ℝ} (hs : 1 ≤ s) (hv : 2 ≤ V)
    (hn : (n:ℝ) ≤ 2*V) (hd : Real.log (2*(d:ℝ)) ≤ 3*s^2)
    (h : 2*(s^3*R)^2 ≤ V) :
    s^3*(R/V) ≤ 1/2 ∧ noise n d (R/V) (s^3) ≤ 4/s := by
  have hp := zero_lt_one.trans_le hs
  have hv' : 0 < V := by linarith
  rw [← mul_div_assoc]
  constructor
  · rw [div_le_iff₀ hv']
    nlinarith only [h,hv,sq_nonneg (s^3*R-1)]
  have hb : (n:ℝ)*(s^3*(R/V))^2 ≤ 1 := by
    rw [← mul_div_assoc,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans
      (by linarith only [mul_le_mul_of_nonneg_left h hv'.le])
  unfold noise
  rw [div_le_div_iff₀ (by positivity) hp]
  have ht : Real.log (2*(d:ℝ))+(n:ℝ)*(s^3*(R/V))^2 ≤ 4*s^2 := by
    linarith only [hd,hb,one_le_pow₀ hs (n := 2)]
  exact (mul_le_mul_of_nonneg_right ht hp.le).trans_eq (by ring)

theorem tile_loss {n d : ℕ} {s V R m η : ℝ} (hs : 1 ≤ s) (hv : 2 ≤ V)
    (hn : (n:ℝ) ≤ 2*V) (hd : Real.log (2*(d:ℝ)) ≤ 3*s^2)
    (h : 2*(s^3*R)^2 ≤ V) (hm : m ≤ 1) (hη : 0 < η)
    (hc : 16*(J+2)*η⁻¹ ≤ s) :
    s^3*(R/V) ≤ 1/2 ∧ 2*(noise n d (R/V) (s^3) +
      2*((J+m)/s)) + 4*(η/16) ≤ η := by
  obtain ⟨h₁,h₂⟩ := tile_noise hs hv hn hd h
  refine ⟨h₁,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ hη] at hc
  have hp := zero_lt_one.trans_le hs
  have he : 2*(4/s+2*((J+m)/s))+4*(η/16) ≤ η := by
    field_simp
    linarith only [hc,hm,Nat.cast_nonneg (α := ℝ) J]
  linarith only [he,h₂]

def tileHeight (a J : ℕ) (s : ℝ) := (s*(a*s)^5)^J

theorem tile_variance (K : Type) [Field K] [NumberField K] (a J : ℕ) (C : ℝ) :
    ∀ᶠ i : ℕ in atTop,
      let s := (i:ℝ)+1
      let V := ((2^i : ℕ):ℝ)^Module.finrank ℚ K
      2 ≤ V ∧ 2*(s^3*(2*C*tileHeight a J s))^2 ≤ V := by
  let M := 2*(2*C*((a:ℝ)^5)^J)^2
  filter_upwards [dyadic_dominates ((3+6*J)*2+1),eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)] with i hd hi hi'
  let s := (i:ℝ)+1
  have hs : 1 ≤ s := by unfold s; simp
  have hp : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hv : (2:ℝ) ≤ ((2^i : ℕ):ℝ) := by
    push_cast
    exact le_self_pow₀ (by norm_num) (by omega)
  have hu : ((2^i : ℕ):ℝ) ≤ ((2^i : ℕ):ℝ)^Module.finrank ℚ K :=
    le_self_pow₀ (by linarith) (by omega)
  refine ⟨hv.trans hu,le_trans ?_ (hd.trans hu)⟩
  have he : tileHeight a J s = ((a:ℝ)^5)^J * s^(6*J) := by
    unfold tileHeight
    rw [pow_mul s 6 J,← mul_pow]
    apply congrArg (·^J)
    ring
  change 2*(s^3*(2*C*tileHeight a J s))^2 ≤ s^_
  rw [he,pow_succ' s ((3+6*J)*2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show M ≤ s by unfold s; linarith only [hi']) (pow_nonneg (zero_lt_one.trans_le hs).le _))
  unfold M
  rw [pow_mul s (3+6*J),pow_add]
  ring

end SarnakK.PrimeTransfer
