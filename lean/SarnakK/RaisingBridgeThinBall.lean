module

public import SarnakK.RaisingBridgeThinStrip
public import SarnakK.HeckeBridgeLog
public import SarnakK.HeckeBridgeProfiles
public import SarnakK.HeckeBridgeNarrow
public import SarnakK.MarkedJensen

/-!
# Choosing a prime ball with effective dyadic shells

Each scale carries its own normalized measure on the radial
coordinate. The almost-everywhere assertion on radii is independent
of the prime asymptotic. Only the final comparison between the two
fixed balls uses the upper and lower estimates from Mitsui.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke MeasureTheory

def radialDistance (u : ℕ) (q : 𝓞 K) : ℝ :=
  dist (((2^u : ℕ) : ℝ)⁻¹ • Frequency.arch K q) 1

def innerRim (A : BallSupply K) (u : ℕ) : Finset (𝓞 K) :=
  (A.T (2^u)).filter (fun q => A.r - stripWidth u < radialDistance u q)

def ThinBall (A : BallSupply K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℕ in atTop,
    realMass (innerRim A u) ≤ C / ((u:ℝ)+1)^2 * realMass (A.T (2^u))

variable {A B : BallSupply K} {u : ℕ}

theorem rim_in_strip (hr : B.r ≤ A.r) (hu : (A.T (2^u)).Nonempty) :
    realMass (innerRim B u) ≤ realMass (A.T (2^u)) *
      stripMass (A.T (2^u)) (primeWeight (A.T (2^u))) (radialDistance u) u B.r := by
  let Q := A.T (2^u)
  let f (q : 𝓞 K) := (Set.Ioo (radialDistance u q) (radialDistance u q+stripWidth u)).indicator
    (fun _ => primeWeight Q q) B.r
  have hx : 0 < realMass Q := realMass_pos hu (fun q hq => (A.bounds _ q hq).1)
  have hi (q : 𝓞 K) (hq : q ∈ innerRim B u) : f q = primeWeight Q q := by
    obtain ⟨hq,hd⟩ := Finset.mem_filter.mp hq
    have ht : radialDistance u q < B.r := Metric.mem_ball.mp ((B.full _ q).mp hq).2.2
    have hh : B.r ∈ Set.Ioo (radialDistance u q) (radialDistance u q+stripWidth u) :=
      ⟨ht,by linarith only [hd]⟩
    exact Set.indicator_of_mem hh _
  have hsub : innerRim B u ⊆ Q :=
    Finset.Subset.trans (Finset.filter_subset _ _) (A.subball B hr _)
  calc
    _ = realMass Q * ∑ q ∈ innerRim B u, f q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hi q hq,primeWeight,mul_inv,← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul,one_div,
        normN,Complex.norm_natCast]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => Set.indicator_nonneg (fun _ _ => primeWeight_nonneg Q q) _)) hx.le

set_option maxHeartbeats 1200000 in
theorem thin_ball (A : BallSupply K) (h : MitsuiBalls K) :
    ∃ B : BallSupply K, B.r < A.r ∧ ThinBall B := by
  let Q (u : ℕ) := A.T (2^u)
  have hsum (u : ℕ) : ∑ q ∈ Q u, primeWeight (Q u) q ≤ 1 := by
    rcases (Q u).eq_empty_or_nonempty with hq|hq
    · simp [hq]
    exact (primeWeight_sum hq (fun q hq => (A.bounds _ q hq).1)).le
  have hthin := thin_strips Q (fun u => primeWeight (Q u)) radialDistance
    (fun u => primeWeight_nonneg _) hsum
  have hv : volume (Set.Ioo 0 A.r) ≠ 0 := by
    rw [Real.volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr A.pos).ne'
  obtain ⟨r,hr,hs⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv (ae_restrict_of_ae hthin)
  obtain ⟨B,hB,_⟩ := A.shrink h hr.1 hr.2.le
  have hsub := hB.trans_lt hr.2
  obtain ⟨c,hc,hl⟩ := B.dyadic_lower
  obtain ⟨C,hC,hu⟩ := A.dyadic_upper
  refine ⟨B,hsub,C/c,by positivity,?_⟩
  filter_upwards [hs,hl,hu] with u ht h₁ h₂
  have hh : (Q u).Nonempty := h₁.1.mono (A.subball B hsub.le _)
  have hm := realMass_pos hh (fun q hq => (A.bounds _ q hq).1)
  rw [← hB] at ht
  calc
    _ ≤ _ := rim_in_strip hsub.le hh
    _ ≤ realMass (Q u) * (1/((u:ℝ)+1)^2) := mul_le_mul_of_nonneg_left ht.le hm.le
    _ ≤ C / ((u:ℝ)+1) * (1/((u:ℝ)+1)^2) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = C/c / ((u:ℝ)+1)^2 * (c/((u:ℝ)+1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁.2 (by positivity)

end SarnakK.PrimeTransfer
