module

public import SarnakK.CharBridgeRecEmbed

/-! # The logarithmic scale of the prime ball in integral coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {i T : ℕ} {A : BallSupply K}

theorem ball_mangoldt (hi : 2 ≤ i) {p : 𝓞 K} (hp : p ∈ A.T (2^i)) :
    ((i:ℝ)+1)/8 ≤ principalMangoldt p := by
  obtain ⟨h₁,h₂,_⟩ := A.bounds _ _ hp
  rw [principalMangoldt_prime h₁]
  have hn : ((2^i:ℕ):ℝ) ≤ ((2^i:ℕ):ℝ)^dK :=
    le_self_pow₀ (by exact_mod_cast (show 0 < (2:ℕ)^i by positivity)) Module.finrank_pos.ne'
  have h₃ : (2:ℝ)^i/2 ≤ Ideal.absNorm (Ideal.span {p}) := by
    push_cast at hn h₂
    linarith
  refine le_trans ?_ (Real.log_le_log (by positivity) h₃)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow]
  have ht : (2:ℝ) ≤ i := by exact_mod_cast hi
  nlinarith [Real.log_two_gt_d9]

theorem ample_box (A : BallSupply K) (e : Coordinates K) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      A.T (2^i) ⊆ centredBox e ((c*2^i:ℕ):ℝ) ∧
      ∀ x ∈ A.T (2^i), ∀ y ∈ A.T (2^i), y-x ∈ centredBox e ((c*2^i:ℕ):ℝ) := by
  obtain ⟨c,hc,hc'⟩ := A.enclosure e
  refine ⟨2*c,by positivity,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ) < 2)).eventually hc'] with i hi
  have hx (x) (h : x ∈ A.T (2^i)) := hi.2.2.2 x (hi.2.2.1 h)
  constructor
  · intro x h
    rw [mem_centredBox,Nat.floor_natCast,mul_assoc]
    exact fun j => (Nat.le_of_lt_succ (hx x h j)).trans (by omega)
  intro x h y g
  rw [mem_centredBox,Nat.floor_natCast,mul_assoc]
  intro j
  rw [map_sub,Pi.sub_apply]
  exact (Int.natAbs_sub_le _ _).trans (by have := hx x h j; have := hx y g j; omega)

theorem density_transfer {E : Finset (𝓞 K)} (hT : 0 < T)
    (hE : (T:ℝ)⁻¹ < ratio K i * E.card) (c : ℕ) :
    ((centredBox e ((c*2^i:ℕ):ℝ)).card:ℝ) ≤
      ((8*(2*c+1)^dK*T:ℕ):ℝ) * (((i:ℝ)+1)/8 * E.card) := by
  have hn : (centredBox e ((c*2^i:ℕ):ℝ)).card ≤
      (2*c+1)^dK * (2^i)^dK := by
    rw [centredBox_card,Nat.floor_natCast,← mul_pow,add_mul,one_mul,mul_assoc 2 c]
    exact Nat.pow_le_pow_left (Nat.add_le_add_left (by positivity : 0 < (2:ℕ)^i) _) _
  rw [ratio,div_mul_eq_mul_div,inv_eq_one_div,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hE
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow (2^i:ℕ)]
  refine (mul_le_mul_of_nonneg_left hE.le (by positivity :
    (0:ℝ) ≤ ((2*c+1:ℕ)^dK:ℕ))).trans_eq ?_
  push_cast
  ring

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport