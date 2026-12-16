module

public import SarnakK.RaisingBridgeMixedMoment
public import SarnakK.RaisingBridgeMarkRoom
public import SarnakK.RaisingBridgeNesting

/-!
# A uniform harmonic bound for all surviving tuple lengths

After the two tuples have been lowered, the remaining radius lies
above X divided by a fixed power of log X. One enlarged annulus
therefore supplies the bound independently of the overlaps.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}


theorem second_room (e : Coordinates K) {L : ℝ} (hL : 1 < L) (B J : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℝ in atTop, 0 < X ∧ 1 < Real.log X ∧
      ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X → ∀ r ≤ J+J, ∀ s ≤ 2,
        harmonicMoment (annulus K (2^s*(2^r*L))
          (X/((2^i : ℕ) : ℝ)^r/((2^u : ℕ) : ℝ)^s)) (fun _ => 1) ≤ M := by
  let D := 2^2*(2^(J+J)*L)
  have hl := zero_lt_one.trans hL
  have hd : 1 < D := by
    have hh := le_mul_of_one_le_left hl.le (one_le_pow₀ (n := J+J) (by norm_num : 1 ≤ (2:ℝ)))
    unfold D
    linarith
  obtain ⟨R,hR,h⟩ := annulus_harmonic_bound e hd
  obtain ⟨Y,hY⟩ := eventually_atTop.1 h
  refine ⟨R^2,by positivity,?_⟩
  filter_upwards [log_room Y (J+J+B*2),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X hroom hx hlog
  refine ⟨hx,hlog,?_⟩
  intro a b i u H hw r hr s hs
  have hq : (2^i : ℝ) ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans hw.small_upper
  have ht : Y ≤ X/((2^i : ℕ) : ℝ)^r/((2^u : ℕ) : ℝ)^s := by
    rw [div_div]
    refine hroom _ (by positivity) ?_
    push_cast
    rw [pow_add,pow_mul]
    have hm := (zero_lt_one.trans hlog).le
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hq r).trans (pow_le_pow_right₀ hlog.le hr))
      ((pow_le_pow_left₀ (by positivity) hw.large_upper s).trans
        (pow_le_pow_right₀ (one_le_pow₀ hlog.le) hs)) (by positivity) (pow_nonneg hm _)
  have hwid : 2^s*(2^r*L) ≤ D := mul_le_mul
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hs)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) hl.le)
    (by positivity) (by positivity)
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (annulus_widen (by positivity) hwid (by positivity)) (fun _ _ _ => by positivity)).trans
    (hY _ ht)

theorem moment_count {L X : ℝ} (hL : 0 < L) (hx : 0 < X) (F : 𝓞 K → ℝ)
    (hF : ∀ m, 0 ≤ F m) :
    ∑ m ∈ annulus K L X, F m ≤ moment L X F * (L*X)^dK := by
  rw [moment,Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have ht : 0 < ‖normN m‖ ∧ ‖normN m‖ ≤ (L*X)^dK := by
    rw [normN,Complex.norm_natCast]
    obtain ⟨ha,hb⟩ := annular_mass hL hx hm
    exact ⟨lt_of_lt_of_le (by positivity) ha,hb⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ ht.1]
  exact mul_le_mul_of_nonneg_left ht.2 (hF _)

end Ordered
end SarnakK.PrimeTransfer
