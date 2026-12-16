module

public import SarnakK.DetectKTensor
public import SarnakK.MarkWaveMonomial

/-! # Lipschitz estimates for the error in homogeneous reconstruction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}


def Regular (e : Coordinates K) (L : ℕ) (B : ℝ) (f : 𝓞 K → ℝ) :=
  ∀ x y : 𝓞 K, ‖rawTime e x‖ ≤ 2*L → ‖rawTime e y‖ ≤ 2*L →
    (L:ℝ)*|f x-f y| ≤ B*‖rawTime e x-rawTime e y‖

theorem mono_diff (hL : 0 < L) {x y : 𝓞 K}
    (hx : ‖rawTime e x‖ ≤ 2*L) (hy : ‖rawTime e y‖ ≤ 2*L) (v : Fin j → Fin dK) :
    |(mono e v x:ℝ)-mono e v y| ≤
      j*(2*(L:ℝ))^j*(‖rawTime e x-rawTime e y‖/L) := by
  let δ := ‖rawTime e x-rawTime e y‖/L
  have hp (i : Fin j) :
      PairBound (2*L) δ 1 (rawTime e x (v i)) (rawTime e y (v i)) := by
    constructor
    · rw [pow_one]; exact (norm_le_pi_norm _ _).trans hx
    · rw [pow_one]; exact (norm_le_pi_norm _ _).trans hy
    rw [pow_one,Nat.cast_one,one_mul]
    refine (norm_le_pi_norm (rawTime e x - rawTime e y) (v i)).trans ?_
    unfold δ
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
    linarith [norm_nonneg (rawTime e x-rawTime e y)]
  have hm := (PairBound.prod (d := fun _ => 1) Finset.univ hp).diff
  simpa only [mono,Int.cast_prod,rawTime,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,Real.norm_eq_abs,δ] using hm

theorem diag_lip (hL : 0 < L) {a b : (Fin j → Fin dK) → ℝ} {W : ℝ}
    (h : ∀ v, (L:ℝ)^j*|a v-b v| ≤ W) :
    Regular e L ((dK:ℝ)^j * (j*2^j*W)) (diag e a-diag e b) := by
  intro x y hx hy
  let δ := ‖rawTime e x-rawTime e y‖
  have hm (v) :
      (L:ℝ)*|(a v-b v)*((mono e v x:ℝ)-mono e v y)| ≤ j*2^j*W*δ := by
    rw [abs_mul]
    calc
      _ ≤ (L:ℝ)*(|a v-b v| *(j*(2*L)^j*(δ/L))) := by
        gcongr
        exact mono_diff hL hx hy v
      _ = (j:ℝ)*2^j*((L:ℝ)^j*|a v-b v|)*δ := by
        rw [mul_pow]
        field_simp
      _ ≤ _ := by unfold δ; gcongr; exact h v
  have he : (diag e a-diag e b) x - (diag e a-diag e b) y =
      ∑ v, (a v-b v)*((mono e v x:ℝ)-mono e v y) := by
    simp only [Pi.sub_apply,diag,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun v _ => hm v)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,δ,mul_assoc]

end SarnakK.PrimeTransfer.MarkWave.Weyl
