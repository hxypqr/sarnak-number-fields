module

public import SarnakK.MarkWavePrimes
public import SarnakK.RaisingBridgeVolumes

/-!
# Cost of the smoothing walk

The number of steps grows linearly in the dyadic exponent. At the
smallest admissible side N the expansion of the summation box costs
only a factor of order P / (i+1)^6 in each coordinate. The same
bound covers all larger sides.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke OrdinaryLaw Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def outer (e : Coordinates K) (N : ℕ) (R : ℝ) : ℕ → Finset (𝓞 K)
  | 0 => cube e N
  | i+1 => centredBox e (N+((i:ℝ)+1)*R)

theorem outer_cover (e : Coordinates K) (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ i, ∀ x ∈ outer e N R i, ∀ b ∈ centredBox e R, x-b ∈ outer e N R (i+1) := by
  intro i x hx b hb
  have hx' : ‖rawTime e x‖ ≤ N + (i:ℝ)*R := by
    cases i with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using cube_raw e hx
    | succ j =>
      rw [Nat.cast_succ]
      exact (raw_centred e (by positivity) x).mp hx
  rw [outer,raw_centred e (by positivity),map_sub,add_mul,one_mul,← add_assoc]
  exact (norm_sub_le _ _).trans (add_le_add hx' ((raw_centred e hR b).mp hb))

theorem outer_bound (e : Coordinates K) {N n : ℕ} {R C x : ℝ}
    (hR : 0 ≤ R) (hc : 1 ≤ C) (hx : 1 ≤ x) (h : N+(n:ℝ)*R ≤ C*x) :
    ((outer e N R n).card : ℝ) ≤ (2*C+1)^dK * x^dK := by
  have hp := zero_le_one.trans hc
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (box_bound e hp hx)
  intro v hv
  rw [raw_centred e (mul_nonneg hp (zero_le_one.trans hx))]
  apply le_trans _ h
  cases n with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using cube_raw e hv
  | succ j =>
    rw [Nat.cast_succ]
    exact (raw_centred e (by positivity) _).mp hv

theorem steps_for_scale (d : ℕ) {θ : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) :
    ∃ m : ℕ, ∀ i : ℕ, ((2^i:ℕ):ℝ)^d * θ^(m*i) ≤ 1 := by
  obtain ⟨m,hm⟩ := ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht')).2
    ((2:ℝ)^d)⁻¹ (by positivity)).exists
  refine ⟨m,fun i => ?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm i,pow_mul,pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity)
    ((mul_le_mul_of_nonneg_left hm.le (by positivity : 0 ≤ (2:ℝ)^d)).trans_eq
      (mul_inv_cancel₀ (by positivity)))

theorem cost_box (e : Coordinates K) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    {i N : ℕ} (hi : ((i:ℝ)+1)^6 ≤ ((2^i:ℕ):ℝ))
    (hN : 2^i*(i+1)^7 ≤ N) :
    ((outer e N (C*((2^i:ℕ):ℝ)^2) (m*i)).card:ℝ) ≤
      (2*(1+(m:ℝ)*C)+1)^dK *
        ((N:ℝ)*((2^i:ℕ):ℝ)/((i:ℝ)+1)^6)^dK := by
  let P : ℝ := ((2^i:ℕ):ℝ)
  let t : ℝ := (i:ℝ)+1
  have hp : 0 < P := by unfold P; positivity
  have ht : 0 < t := by unfold t; positivity
  have hn : 1 ≤ (N:ℝ) := by
    exact_mod_cast (show 1 ≤ N from Nat.succ_le_iff.mpr ((by positivity : 0 < 2^i*(i+1)^7).trans_le hN))
  have hl : P*t^7 ≤ (N:ℝ) := by unfold P t; exact_mod_cast hN
  let x := (N:ℝ)*P/t^6
  have hx : (N:ℝ) ≤ x := by
    rw [show x = (N:ℝ)*P/t^6 from rfl,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
  have hs : (i:ℝ)*P^2 ≤ x := by
    have hi' : (i:ℝ) ≤ t := le_add_of_nonneg_right zero_le_one
    refine (mul_le_mul_of_nonneg_right hi' (sq_nonneg P)).trans ?_
    unfold x
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl : t*P^2*t^6 ≤ P*t^7*P)
      (mul_le_mul_of_nonneg_right hl hp.le)
  refine outer_bound e (by positivity) (le_add_of_nonneg_right (by positivity)) (hn.trans hx) ?_
  rw [Nat.cast_mul,add_mul,one_mul]
  refine add_le_add hx ?_
  calc
    _ = m * C * ((i:ℝ)*P^2) := by unfold P; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

end SarnakK.PrimeTransfer.MarkWave
