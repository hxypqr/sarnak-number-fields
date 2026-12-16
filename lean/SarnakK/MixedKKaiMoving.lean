module

public import SarnakK.MixedKKaiModel

/-!
# Using the cutoff at a fixed multiple of the counting radius

This separates the radius in a chosen integral basis from the larger
radius in which the analytic full-box estimate is available.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable {c : ℕ}

theorem scaled_tendsto (hc : 0 < c) : Tendsto (fun N : ℕ => c*N) atTop atTop :=
  tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hc) tendsto_id

theorem scaled_room (hc : 0 < c) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      Real.log (N:ℝ)^A ≤ cutoff (c*N) ∧
      truncation (c*N) * Real.log (N:ℝ)^A ≤ N := by
  have ht := scaled_tendsto hc
  filter_upwards [ht.eventually (cutoff_room A),ht.eventually (cutoff_room (A+1)),
    logN_tendsto.eventually (eventually_ge_atTop (c:ℝ)),eventually_gt_atTop 0]
    with N h₁ h₂ hL hN
  have h₀ : 0 < (c:ℝ) := by positivity
  have h : Real.log (N:ℝ) ≤ Real.log (↑(c*N):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hc)
  have hp := pow_le_pow_left₀ (h₀.le.trans hL) h A
  refine ⟨hp.trans h₁.1,?_⟩
  have hu := h₂.2
  change truncation (c*N) * Real.log (↑(c*N):ℝ)^(A+1) ≤ ↑(c*N) at hu
  rw [pow_succ,Nat.cast_mul] at hu
  apply le_of_mul_le_mul_left _ h₀
  rw [mul_comm (c:ℝ),mul_assoc]
  rw [Nat.cast_mul] at hp
  have ht' : (c:ℝ) ≤ Real.log (↑(c*N):ℝ) := hL.trans h
  rw [Nat.cast_mul] at ht'
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hp ht' h₀.le (pow_nonneg (h₀.le.trans ht') _))
    (by unfold truncation; positivity)) hu

theorem scaled_le (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, cutoff (c*N) ≤ N := by
  filter_upwards [scaled_room hc 0] with N h
  have hs := h.2
  rw [pow_zero,mul_one] at hs
  have ht : (cutoff (c*N):ℝ) ≤ truncation (c*N) := by
    unfold truncation
    exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_self_pow₀ (by linarith : (1:ℝ) ≤ cutoff (c*N)+2) (by omega))
  exact_mod_cast ht.trans hs

theorem scaled_sieve (hc : 0 < c) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((cutoff (c*N):ℝ)+2)^(depth (c*N)+1)*(m+1) < N ∧
      ∀ w, 2 ≤ w → (classModulus w:ℝ) ≤ 2*Real.log (N:ℝ) →
        w ≤ cutoff (c*N) ∧ (classModulus w:ℝ) ≤ cutoff (c*N)+2 := by
  filter_upwards [(scaled_tendsto hc).eventually (sieve_room (c*(m+1))),
    eventually_gt_atTop 0] with N h hN
  constructor
  · have ht := h.1
    change ((cutoff (c*N):ℝ)+2)^(depth (c*N)+1)*(↑(c*(m+1))+1) < ↑(c*N) at ht
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at ht
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (c:ℝ))
    refine lt_of_le_of_lt ?_ ht
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  intro w hw hq
  exact h.2 w hw (hq.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hc))
    (by norm_num)))

theorem scaled_eventually (hc : 0 < c) (e : Coordinates K) (A : ℕ) (S : Finset (Finset (Fin m))) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, 2 ≤ w → (classModulus w:ℝ) ≤ 2*Real.log (N:ℝ) →
      ∀ b : CubeSpace (𝓞 K) m,
      |weighted (centredBox e N) w S b (primeModel K (cutoff (c*N))) - mainValue e w S b N| ≤
        (Real.log (N:ℝ)^A)⁻¹ * (classScale N:ℝ)^(dK*(m+1)) := by
  obtain ⟨k,hk⟩ := primeModel_polylog K
  obtain ⟨j,hj⟩ := sieve_exp_polylog (S.card*dK)
  obtain ⟨C,hC,ht⟩ := eulerTail_rate K m
  filter_upwards [eventually_gt_atTop 0,scaled_sieve hc m,scaled_le hc,hk,hj,
    (cutoff_tendsto.comp (scaled_tendsto hc)).eventually ht,scaled_room hc (k*S.card+j+A+1),
    logN_tendsto.eventually (eventually_ge_atTop 1),
    logN_tendsto.eventually (eventually_ge_atTop
      (volume.real (cubeBody dK m)*(loss dK m+2+C)))] with N hN hr hq hk' hj' ht' hδ hL hlarge
  intro w hw hq' b
  obtain ⟨hw₀,hw₁⟩ := hr.2 w hw hq'
  exact cramer_bound_at (R:=c*N) e hN w S b hw₀ hw₁ hr.1 A k j hL (hk' _ hq 1)
    (hj' _ fun p hp => ⟨(mem_sieve hp).1,(mem_sieve hp).2.trans hq⟩)
    hC (ht' S) hδ.1 hδ.2 hlarge

theorem scaled_counts (hc : 0 < c) (e : Coordinates K) :
    ModelCounts e (fun N => primeModel K (cutoff (c*N))) := by
  intro m _ A
  filter_upwards [eventually_all.mpr (fun S : Finset (Finset (Fin m)) =>
    scaled_eventually hc e A S)] with N hN w hw hq b _ S
  exact hN S w hw hq b

end SarnakK.PrimeClasses.Kai
