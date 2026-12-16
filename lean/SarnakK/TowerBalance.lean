module

public import SarnakK.TowerTolerance
public import SarnakK.RaisingBridgeBalance

/-!
# Sampling with variable budgets and a controlled starting index
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


open Real

variable {S C L T M : ℝ} {J F H K ε : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
theorem sampling_balance_rate (hS : 0 ≤ S) (hC : 0 ≤ C) (hL : 0 < L)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hJ : ∀ m, 0 ≤ J m)
    (hF : ∀ m, 0 ≤ F m) (hH : ∀ m, 0 ≤ H m) (he : ∀ m, 0 < ε m)
    (hJ' : RealTowerBound J) (hF' : RealTowerBound F)
    (hH' : RealTowerBound H) (hK' : RealTowerBound K)
    (he' : RealTowerBound (fun m => (ε m)⁻¹)) :
    TowerEventually (fun m i => let x := (i:ℝ)+1
      ∀ {N A Z n s δ B : ℝ}, x^7 ≤ N → 0 ≤ A → A ≤ T*N/x^7 →
        Z ≤ F m*x^2 → 0 ≤ n → 2/n ≤ J m*x/N → 0 ≤ s → s ≤ S →
        δ*s*B^2 ≤ K m/x → samplingBudget s δ B (H m) M A C L (2/n) (x^4/N) Z n (ε m)) := by
  let Q (m : ℕ) := L * (C^2 + J m*T*C)
  let g (m : ℕ) := S * H m^2 * max C 1
  have hq (m) : 0 ≤ Q m := by have := hJ m; unfold Q; positivity
  have hg (m) : 0 ≤ g m := by unfold g; positivity
  have hq' : RealTowerBound Q :=
    (RealTowerBound.const L).mul ((RealTowerBound.const (C^2)).add
      ((hJ'.mul (.const T) (fun _ => hT)).mul (.const C) (fun _ => hC)))
      (fun m => by have := hJ m; positivity)
  have hg' : RealTowerBound g :=
    ((RealTowerBound.const S).mul (hH'.pow hH 2) (fun _ => sq_nonneg _)).mul
      (.const (max C 1)) (fun _ => le_max_of_le_left hC)
  obtain ⟨b,hb,hb',ht⟩ := tolerance_rate hC hq hg he hq' hg' he'
  have hb₀ (m) := (hb m).le
  have h₁ : RealTowerBound (fun m => (2*K m + J m*(H m*M)^2)/b m) := by
    have h := (hH'.mul (.const M) (fun _ => hM)).pow (fun m => mul_nonneg (hH m) hM) 2
    have h₂ : RealTowerBound (fun m => 2*K m) := by
      simpa only [two_mul] using hK'.add hK'
    exact (h₂.add (hJ'.mul h (fun _ => sq_nonneg _))).div hb' hb₀
  have h₂ : RealTowerBound (fun m => 4*J m*(|log L|+F m)/b m) :=
    (((RealTowerBound.const 4).mul hJ' hJ).mul ((RealTowerBound.const |log L|).add hF')
      (fun m => add_nonneg (abs_nonneg _) (hF m))).div hb' hb₀
  have h₃ := ((RealTowerBound.const (2*T)).mul hF' hF).div hb' hb₀
  apply (TowerEventually.index (h₁.maximum (h₂.maximum h₃))).mono
  intro m i hi
  let x := (i:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨hz,hd,hp⟩ := (show (2*K m+J m*(H m*M)^2)/b m ≤ x ∧
      4*J m*(|log L|+F m)/b m ≤ x ∧ 2*T*F m/b m ≤ x by
    simpa only [max_le_iff] using hi.trans (le_add_of_nonneg_right zero_le_one : (i:ℝ) ≤ x))
  dsimp only
  intro N A Z n s δ B hN hA hA' hZ hn hw hs hs' hK
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨hw',hq₁,hd',hp'⟩ := balance_bounds hx hN (hJ m) hT (hF m)
    (show 0 ≤ 2/n by positivity) hA hw hA' hZ L
  have h (y : ℝ) (hy : y/b m ≤ x) : y/x ≤ b m := by
    rw [div_le_iff₀ hx',mul_comm]
    exact (div_le_iff₀ (hb m)).mp hy
  refine sampling_of_small hs hC (hb m) (hq m) (ht m).1 (ht m).2 ?_ ?_ ?_
    (hd'.trans (h _ hd)) (hp'.trans (h _ hp))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hq₁ hC) _) hL.le
  refine (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right hw' (sq_nonneg (H m*M)))).trans ?_
  exact (show 2*(K m/x)+J m/x*(H m*M)^2 = (2*K m+J m*(H m*M)^2)/x
    by ring).trans_le (h _ hz)

end SarnakK.PrimeTransfer
