module

public import SarnakK.MixedKKaiBoxes
public import SarnakK.MixedKKaiBasis

/-!
# Basis-independent use of the convex-domain Gowers estimate

Kai, Corollary 9.2 (arXiv:2306.16983), uses a norm-length compatible basis.
Here it is enough to assume that estimate in one basis of the ring of
integers. Both the box and its Cramér cutoff are compared at the enlarged
ambient radius.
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


open OrdinaryLaw Metric
local notation "V" => (Fin dK → ℝ)

/-- Convex-domain estimate for one fixed basis, with the strict cutoff
parameter of Kai equal to `q+1`. -/
def ConvexSaving (f : Coordinates K) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ A : ℕ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, Real.exp (Real.log (N:ℝ) ^ (1/100:ℝ)) < (q:ℝ)+1 →
      (q:ℝ)+1 < Real.exp (Real.log (N:ℝ) ^ (1/3:ℝ)) →
    ∀ Ω : Set V, Convex ℝ Ω → Ω ⊆ closedBall 0 (N:ℝ) →
      boxUniformity (centredBox f N) r
        (fun x => if rawTime f x ∈ Ω then principalMangoldt x - primeModel K q x else 0) ≤
        C / Real.log (N:ℝ)^A

theorem scaled_range {c : ℕ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (Real.log (↑(c*N):ℝ) ^ (1/100:ℝ)) < (cutoff N:ℝ)+1 ∧
      (cutoff N:ℝ)+1 < Real.exp (Real.log (↑(c*N):ℝ) ^ (1/3:ℝ)) := by
  filter_upwards [cutoff_range,cutoff_spec,logN_tendsto.eventually
    (rpow_gap (by norm_num : (1/50:ℝ)<1/10) 5),logN_tendsto.eventually
    (eventually_ge_atTop (Real.log c)),logN_tendsto.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with N h h' h₁ h₂ h₃ hN
  have hL : Real.log (N:ℝ) ≤ Real.log (↑(c*N):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hc)
  have hN' : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  refine ⟨?_,h.2.trans_le (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow hN' hL (by norm_num)))⟩
  have hs : Real.log (↑(c*N):ℝ) ≤ Real.log (N:ℝ)^2 := by
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    change _ ≤ Real.log (N:ℝ) at h₂ h₃
    nlinarith
  have hr := Real.rpow_le_rpow (hN'.trans hL) hs (by norm_num : (0:ℝ) ≤ 1/100)
  rw [← Real.rpow_natCast_mul hN',show ((2:ℕ):ℝ)*(1/100) = 1/50 by norm_num] at hr
  have hQ : (0:ℝ) < cutoff N := by unfold cutoff; positivity
  refine lt_trans ?_ (lt_add_one (cutoff N:ℝ))
  rw [← Real.lt_log_iff_exp_lt hQ]
  change 5 * Real.log (N:ℝ) ^ (1/50:ℝ) ≤ Real.log (N:ℝ) ^ (1/10:ℝ) at h₁
  obtain ⟨hy,_,hl,_⟩ := h'
  linarith

theorem ConvexSaving.cramer {f : Coordinates K} (h : ConvexSaving f) (e : Coordinates K) :
    CramerSaving e := by
  intro r hr A hA
  obtain ⟨C,hC,h₀⟩ := h r hr A hA
  obtain ⟨c,hc,hencl⟩ := convex_enclosure e f
  obtain ⟨M,hM,hratio⟩ := ratio_eventually e f r c hc
  have hM₀ := zero_lt_one.trans_le hM
  have ht : Tendsto (fun N : ℕ => c*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hc) tendsto_id
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [hratio,scaled_range hc,ht.eventually h₀,
    eventually_gt_atTop 0,logN_tendsto.eventually (eventually_gt_atTop 0)] with
    N hR hQ hU hN hL
  obtain ⟨hB,Ω,hΩ,hbox,he⟩ := hencl N
  specialize hU (cutoff N) hQ.1 hQ.2 Ω hΩ hbox
  have hsub := restrict_uniformity hB hr hM hR.1 hR.2.1 hR.2.2
    (fun x => principalMangoldt x-primeModel K (cutoff N) x)
  unfold restrictBox at hsub
  simp only [he] at hsub
  refine hsub.trans ((mul_le_mul_of_nonneg_left hU hM₀.le).trans ?_)
  rw [← mul_div_assoc]
  have hl : Real.log (N:ℝ) ≤ Real.log (↑(c*N):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left N hc)
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hL A)
    (pow_le_pow_left₀ hL.le hl A)

theorem ConvexSaving.quantitative {f : Coordinates K} (h : ConvexSaving f)
    (e : Coordinates K) : QuantitativeKai e :=
  (h.cramer e).quantitative

end SarnakK.PrimeClasses.Kai
