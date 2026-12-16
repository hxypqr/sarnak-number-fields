module

public import SarnakK.CharBridgeSecond
public import SarnakK.RaisingBridgeMarkRoom

/-! # The lower factor in a marked dyadic window -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Filter Hecke SarnakK.ColourMatrix
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem MarkedWindow.small_norm {a b B J i u h : ℕ} {X : ℝ}
    (hw : MarkedWindow a b B J i u h X) (hX : 2 ≤ Real.log X)
    {A : BallSupply K} {p : 𝓞 K} (hp : p ∈ A.T (2^i)) :
    elemNorm p ≤ (Real.log X)^(2*dK) := by
  have hs : ((2^i : ℕ) : ℝ) ≤ Real.log X := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (le_self_pow₀ (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num))
      (by decide : 2 ≠ 0)).trans hw.small_upper
  have hl : 1 ≤ Real.log X := by linarith
  have hh : 5/4 ≤ (Real.log X)^dK :=
    (by linarith : 5/4 ≤ Real.log X).trans (le_self_pow₀ hl Module.finrank_pos.ne')
  rw [two_mul,pow_add]
  exact (A.bounds _ _ hp).2.2.trans (mul_le_mul hh (pow_le_pow_left₀ (by positivity) hs _)
    (by positivity) (pow_nonneg (by linarith) _))

theorem marked_second_low (H : Hypothesis K)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ B J m : ℕ, 2 ≤ m → ∀ᶠ X : ℝ in atTop,
      ∀ {a b i u h}, MarkedWindow a b B J i u h X →
      ∀ A : BallSupply K, ∀ P ⊆ A.T (2^i), P.Nonempty →
      ∀ {d : ℕ}, 0 < d → d ≤ 2^i →
      ∀ η : MulChar (labelRing K d) ℂ, ∀ F : 𝓞 K → ℂ, EigenResidue η F →
      ∀ σ : ↥(normOne K) →ₜ* Circle, LowGrowth d σ L C ((Real.log X)^m) →
      ∀ t : ℝ, |t| ≤ 2^i →
        ‖secondFactor P J F σ t W (X / (2^u : ℝ))‖ ≤ X^(-(dK:ℝ)/64) := by
  obtain ⟨L,hL,hl⟩ := low_secondFactor H W hW hw hr hs hC
  refine ⟨L,hL,?_⟩
  intro B J m hm
  filter_upwards [hl m J,log_room 1 (B*2),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with X hx hroom hp hh
  intro a b i u h hwin A P hP hn d hd hd' η F hF σ hσ t ht
  have hu : 0 < (2^u:ℝ) := by positivity
  have hl' : 1 ≤ Real.log X := by linarith
  have hi : (2^i:ℝ) ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num))
      (by decide : 2 ≠ 0)).trans hwin.small_upper
  have hq : (2^u:ℝ)^2 ≤ X := by
    have h₁ := hroom ((2^u:ℝ)^2) (by positivity)
      ((pow_le_pow_left₀ hu.le hwin.large_upper 2).trans_eq (pow_mul _ _ _).symm)
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < (2^u:ℝ)^2)).mp h₁
  have hy : X ≤ (X / (2^u:ℝ))^2 := by
    rw [div_pow,le_div_iff₀ (by positivity),sq X]
    exact mul_le_mul_of_nonneg_left hq hp.le
  have hlim : 1 + 2^i ≤ (Real.log X)^m := by
    refine le_trans ?_ (pow_le_pow_right₀ hl' hm)
    nlinarith
  have hd'' : (d : ℝ) ≤ (2^i:ℝ) := by exact_mod_cast hd'
  exact hx hd (hd''.trans ((le_add_of_nonneg_left zero_le_one).trans hlim)) η F hF σ hσ t
    ((add_le_add le_rfl ht).trans hlim) _ (div_pos hp hu) hy P hn
    (fun p h => (A.bounds _ _ (hP h)).1) (fun p h => hwin.small_norm hh (hP h))

end SarnakK.PrimeTransfer
