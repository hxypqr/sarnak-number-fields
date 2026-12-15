module

public import Mathlib

/-!
# Passing from short boxes to the iterated local estimate

This is the diagonal argument in the proof of Theorem 1.2 of
*Ordinary Chowla correlations and Möbius disjointness over number fields*.
Fix the order and the archimedean annulus first. The function `U h X` denotes
the resulting normalized local average. The short-box estimate is a hypothesis.
There is no assumption of joint convergence for arbitrary diverging pairs.
-/

@[expose] public section

namespace SarnakK
open Filter Topology

/-- Every fixed integral power of the side length is eventually at most
the ambient scale. See `subpower_iff_logRatio` for the logarithmic form. -/
def Subpower (h : ℕ → ℕ) (X : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ i : ℕ in atTop, (h i : ℝ) ^ k ≤ X i

theorem subpower_iff_logRatio {h : ℕ → ℕ} {X : ℕ → ℝ}
    (hh : Tendsto h atTop atTop) (hX : Tendsto X atTop atTop) :
    Subpower h X ↔
      Tendsto (fun i => Real.log (h i : ℝ) / Real.log (X i)) atTop (𝓝 0) := by
  have h₁ := hh.eventually (eventually_ge_atTop 1)
  have h₂ := hX.eventually (eventually_gt_atTop 1)
  rw [Metric.tendsto_nhds]
  constructor
  · intro hs ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk₀ : (0 : ℝ) < k := lt_trans (by positivity : (0 : ℝ) < 1 / ε) hk
    have hk' : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk₀, mul_comm]
      exact (div_lt_iff₀ hε).mp hk
    filter_upwards [h₁, h₂, hs k] with i hi hXi hki
    have hi' : (1 : ℝ) ≤ h i := by exact_mod_cast hi
    have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans_le hi') k) hki
    rw [Real.log_pow] at hlog
    have hp := Real.log_pos hXi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hi') hp.le)]
    apply lt_of_le_of_lt _ hk'
    rw [div_le_div_iff₀ hp hk₀, mul_comm, one_mul]
    exact hlog
  · intro hlim k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    filter_upwards [h₁, h₂, hlim (1 / ((k : ℝ) + 1)) (by positivity)] with i hi hXi hli
    have hi' : (1 : ℝ) ≤ h i := by exact_mod_cast hi
    have hp := Real.log_pos hXi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hi') hp.le),
      div_lt_div_iff₀ hp hk, one_mul] at hli
    rw [← Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hi') k)
      (zero_lt_one.trans hXi), Real.log_pow]
    linarith only [hli, Real.log_nonneg hi']

/-- The sequential Gowers-norm conclusion of the short-box theorem
at one fixed order and on one fixed annulus. -/
def ShortBoxDecay (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ (h : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto h atTop atTop → Tendsto X atTop atTop → Subpower h X →
      Tendsto (fun i => U (h i) (X i)) atTop (𝓝 0)

/-- A uniform power threshold, depending only on the accuracy and the
parameters fixed in `U`. -/
def PowerThreshold (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ h : ℕ, M ≤ h → ∀ X : ℝ,
    max (M : ℝ) ((h : ℝ) ^ M) ≤ X → |U h X| < ε

/-- For each sufficiently large fixed side length, the threshold for
the ambient scale may depend on that side length. -/
def RegularLocal (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ᶠ X : ℝ in atTop, |U h X| < ε

/-- The diagonal selection yields a uniform power threshold. Conversely
such a threshold suffices along every diverging subpower sequence. -/
theorem shortBoxDecay_iff_powerThreshold {U : ℕ → ℝ → ℝ} :
    ShortBoxDecay U ↔ PowerThreshold U := by
  constructor
  · intro hU ε hε
    by_contra hbad
    push Not at hbad
    have hex : ∀ i : ℕ, ∃ h : ℕ, ∃ X : ℝ,
        i ≤ h ∧ (i : ℝ) ≤ X ∧ (h : ℝ) ^ i ≤ X ∧ ε ≤ |U h X| := by
      intro i
      obtain ⟨h, hh, X, hX, hu⟩ := hbad i
      exact ⟨h, X, hh, (le_max_left _ _).trans hX, (le_max_right _ _).trans hX, hu⟩
    choose h X hw using hex
    have hh : Tendsto h atTop atTop := by
      exact tendsto_atTop_atTop.mpr fun b => ⟨b, fun i hi => hi.trans (hw i).1⟩
    have hX : Tendsto X atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact ⟨N, fun i hi => hN.trans ((Nat.cast_le.mpr hi).trans (hw i).2.1)⟩
    have hs : Subpower h X := by
      intro k
      filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (1 : ℕ)] with i hk hi
      have hi' : (1 : ℝ) ≤ h i := by exact_mod_cast hi.trans (hw i).1
      exact (pow_le_pow_right₀ hi' hk).trans (hw i).2.2.1
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp (hU h X hh hX hs) ε hε).exists
    rw [Real.dist_eq, sub_zero] at hi
    exact (not_lt_of_ge (hw i).2.2.2) hi
  · intro hu h X hh hX hs
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := hu ε hε
    filter_upwards [hh.eventually (eventually_ge_atTop M),
      hX.eventually (eventually_ge_atTop (M : ℝ)), hs M] with i hi hXi hMi
    rw [Real.dist_eq, sub_zero]
    exact hM (h i) hi (X i) (max_le hXi hMi)

theorem regularLocal_of_shortBoxDecay {U : ℕ → ℝ → ℝ} (hU : ShortBoxDecay U) :
    RegularLocal U := by
  intro ε hε
  obtain ⟨M, hM⟩ := shortBoxDecay_iff_powerThreshold.mp hU ε hε
  filter_upwards [eventually_ge_atTop M] with h hh
  exact eventually_atTop.mpr ⟨max (M : ℝ) ((h : ℝ) ^ M), hM h hh⟩

/-- The literal iterated limit in the manuscript. The two-sided eventual
bound supplies both boundedness conditions for the real limsup. -/
theorem tendsto_limsup_of_regularLocal {U : ℕ → ℝ → ℝ} (hu : RegularLocal U) :
    Tendsto (fun h => limsup (U h) atTop) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε)] with h hh
  let S := {b : ℝ | ∀ᶠ X : ℝ in atTop, U h X ≤ b}
  have hmem : ε / 2 ∈ S := hh.mono fun _ hx => (abs_lt.mp hx).2.le
  have hlo : ∀ b ∈ S, -(ε / 2) ≤ b := by
    intro b hb
    have hb' : ∀ᶠ X : ℝ in atTop, U h X ≤ b := hb
    obtain ⟨X, hx, hx'⟩ := (hh.and hb').exists
    exact (abs_lt.mp hx).1.le.trans hx'
  have h₁ : -(ε / 2) ≤ sInf S := le_csInf ⟨_, hmem⟩ hlo
  have h₂ : sInf S ≤ ε / 2 := csInf_le ⟨_, hlo⟩ hmem
  rw [Real.dist_eq, sub_zero, abs_lt]
  change -ε < sInf S ∧ sInf S < ε
  exact ⟨lt_of_lt_of_le (by linarith only [hε]) h₁, lt_of_le_of_lt h₂ (by linarith only [hε])⟩

theorem tendsto_limsup_of_shortBoxDecay {U : ℕ → ℝ → ℝ} (hU : ShortBoxDecay U) :
    Tendsto (fun h => limsup (U h) atTop) atTop (𝓝 0) :=
  tendsto_limsup_of_regularLocal (regularLocal_of_shortBoxDecay hU)

end SarnakK
