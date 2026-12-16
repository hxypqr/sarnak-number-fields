module

public import SarnakK.KaiKBallLoss

/-!
# Simultaneous choices of the ambient and averaging scales
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

namespace BallSieve.Frame
variable {e : Coordinates K} (B : Frame e) {n H : ℕ} {r : ℝ}

theorem short_window (hn : 0 < n) (hL : B.L ≤ Real.log (n:ℝ))
    (h₁ : 1 ≤ Real.log (n:ℝ)) (h₂ : 2*B.c ≤ Real.log (n:ℝ)) :
    ∃ H : ℕ, 1 ≤ H ∧ (↑(B.L*n):ℝ) ≤ H * Real.log (↑(B.L*n):ℝ)^2 ∧
      centredBox e H ⊆ centredBox e ((B.L*n:ℕ):ℝ) ∧
      B.width n H ≤ 1 ∧ B.width n H ≤ 2*B.c / Real.log (n:ℝ) := by
  let L := Real.log (n:ℝ)
  let H := ⌈(n:ℝ)/L⌉₊
  have hp : 0 < L := zero_lt_one.trans_le h₁
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu : n ≤ B.L*n := Nat.le_mul_of_pos_left _ B.pos
  have hl : L ≤ Real.log (↑(B.L*n):ℝ) :=
    Real.log_le_log hn' (by exact_mod_cast hu)
  have ht : (n:ℝ) ≤ H * L := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hH : (H:ℝ) ≤ 2*((n:ℝ)/L) := by
    have hs : 1 ≤ (n:ℝ)/L := (one_le_div hp).mpr (Real.log_le_self hn'.le)
    have hc := Nat.ceil_lt_add_one (zero_le_one.trans hs)
    unfold H
    linarith
  have hw : B.width n H ≤ 2*B.c / L := by
    unfold width
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH B.c_pos.le) hn'.le).trans_eq ?_
    field_simp
  refine ⟨H,Nat.ceil_pos.mpr (div_pos hn' hp),?_,?_,
    hw.trans ((div_le_one hp).mpr h₂),hw⟩
  · calc
      _ = (B.L:ℝ)*n := by rw [Nat.cast_mul]
      _ ≤ L * (H * L) := mul_le_mul hL ht hn'.le hp.le
      _ = H * L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl _) (by positivity)
  have hle : H ≤ n := Nat.ceil_le.mpr (div_le_self hn'.le h₁)
  intro x hx
  rw [mem_centredBox,Nat.floor_natCast] at hx ⊢
  exact fun i => (hx i).trans (hle.trans hu)

theorem raw_ball_log (h : CramerSaving e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        |B.sum n r - (n:ℝ)^dK * B.coeff * r^dK| ≤ C * (n:ℝ)^dK / Real.log n := by
  obtain ⟨C,hC,hsm⟩ := smoothed h
  have ht : Tendsto (fun n : ℕ => B.L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n B.pos) tendsto_id
  have hc := B.c_pos
  have hu := B.coeff_pos
  have hloss := shell_nonneg dK
  have hb := B.pos
  refine ⟨C * (B.L:ℝ)^dK + B.coeff * shell dK * (2*B.c),by positivity,?_⟩
  filter_upwards [ht.eventually hsm,logN_tendsto.eventually (eventually_ge_atTop (B.L:ℝ)),
    logN_tendsto.eventually (eventually_ge_atTop 1),
    logN_tendsto.eventually (eventually_ge_atTop (2*B.c)),eventually_gt_atTop 0]
    with n hs hL h₁ h₂ hn r hr hr'
  obtain ⟨H,hH,hN,ha,hw,hw'⟩ := B.short_window hn hL h₁ h₂
  let E := C * (↑(B.L*n):ℝ)^dK / Real.log (↑(B.L*n):ℝ)
  have he : E ≤ C * (B.L:ℝ)^dK * (n:ℝ)^dK / Real.log n := by
    have hl := Real.log_le_log (by positivity : (0:ℝ)<n)
      (show (n:ℝ) ≤ (↑(B.L*n):ℝ) by exact_mod_cast Nat.le_mul_of_pos_left n B.pos)
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ C * (↑(B.L*n):ℝ)^dK)
      (zero_lt_one.trans_le h₁) hl).trans_eq ?_
    rw [Nat.cast_mul,mul_pow,mul_assoc]
  refine (B.total_error hn hH hw hr hr' (E:=E) (fun s h' =>
    hs H hN ha _ (B.contained n s) (B.smooth_enclosure hn h' hw))).trans ?_
  refine (add_le_add he (mul_le_mul_of_nonneg_left hw' (by positivity :
    0 ≤ (n:ℝ)^dK * B.coeff * shell dK))).trans_eq ?_
  ring

end BallSieve.Frame
end SarnakK.PrimeClasses.Kai
