module

public import SarnakK.RaisingBridgeArchLoss

/-!
# Excluding significant families with a common archimedean character

The neighborhood used by the moving test has relative radius 2⁻ⁱ.
No subdivision is needed for the individual slow factors.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

theorem LocalWindows.increase {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)}
    {H C C' : ℝ} (w : LocalWindows I L X H C)
    (hx : 0 < X) (hh : 0 < H) (h : C ≤ C') : LocalWindows I L X H C' := by
  refine ⟨w.inside,fun n => (w.overlap n).trans h,?_⟩
  intro η hη hη'
  obtain ⟨E,hE,hs⟩ := w.boundary η hη hη'
  exact ⟨E,hE.trans (by gcongr),hs⟩

theorem LocalWindows.budget {ι : Type} [Fintype ι] {I : ι → Set (𝓞 K)}
    {H C : ℝ} {k : ℕ} (w : LocalWindows I L X H (C*(k+1)))
    (hx : 0 < X) (hh : 0 < H) (hD : 2 ≤ D) (hk : k ≤ D) (hc : C ≤ D) :
    LocalWindows I L X H ((D:ℝ)^3) := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hk' : (k:ℝ) ≤ D := Nat.cast_le.mpr hk
  apply w.increase hx hh
  rw [pow_succ' _ 2]
  exact mul_le_mul hc (by nlinarith only [hd,hk',sq_nonneg ((D:ℝ)-2)])
    (by positivity) (by positivity)

set_option maxHeartbeats 1600000 in
theorem ArchInput.exclude (hin : ArchInput A a b B J L R) (e : Coordinates K)
    (ha : 0 < a) (hb : 1 < b) (hL : 1 < L) (hβ : 0 ≤ β) (hc : 0 < c) :
    ArchExclusion A e a b B J L β c R := by
  obtain ⟨M,hM,C₀,hC₀,hinput⟩ := hin
  obtain ⟨C,δ,hC,hδ,hwin⟩ := local_windows e hL hβ hc
  have hlarge := primary_eventually ha ((eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max C C₀))))
  refine ⟨max M (archExponent dK J*2),lt_max_of_lt_left hM,?_⟩
  filter_upwards [hinput,second_factor_bound A ha hb B J,hlarge,log_room δ⁻¹ J,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ)),eventually_gt_atTop (0:ℝ)]
      with X htest hmoment hidx hroom hlog hx
  intro i u H hw P hp hm D hi hpow
  rintro ⟨ι,inst,x,I,k,hk,w,α,ψ,g,hα,hψ,hg,hcorr⟩
  obtain ⟨hi₀,hi'⟩ := hidx hw
  have hd : 2 ≤ D := by omega
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hl : max C C₀ ≤ (D:ℝ) := hi'.trans (Nat.cast_le.mpr (by omega))
  have hH : 1 ≤ (H:ℝ) := by
    exact_mod_cast (show 1 ≤ H from lt_of_lt_of_le (by positivity) hw.long)
  have hh := zero_lt_one.trans_le hH
  have hsmall : (H:ℝ) ≤ δ*X := by
    have h := hroom _ hh hw.side_upper
    rw [le_div_iff₀ hh,inv_mul_le_iff₀ hδ] at h
    exact h
  have hw' := (hwin hH hsmall w).budget hx hh hd hk ((le_max_left _ _).trans hl)
  have hpow' (n : ℕ) (hn : n ≤ max M (archExponent dK J*2)) :
      D^n ≤ 2^i := (Nat.pow_le_pow_right (by omega) hn).trans hpow
  have he := htest hw P hp hm α hα D (hpow' _ (le_max_left _ _))
    ((D:ℝ)^3) (one_le_pow₀ hd')
  have hρ : ((2:ℝ)^i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hε : 0 ≤ movingLoss A P J i u H D C₀ ((D:ℝ)^3) X := by
    unfold movingLoss markSecond
    positivity
  have hbound := hw'.periodic (by positivity) hρ hε
    (WindowFactor.of_lipschitz (Nat.cast_nonneg D) hh hg.unit hg.lip) hψ he
  exact (hw.arch_loss hb hlog hx hd (hpow' _ (le_max_right _ _)) hC₀.le
    ((le_max_right _ _).trans hl) (by positivity) le_rfl (hmoment hw P hp hm D hi)).not_ge
      (hcorr.trans hbound)

end SarnakK.PrimeTransfer
