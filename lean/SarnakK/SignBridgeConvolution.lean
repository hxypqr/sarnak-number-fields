module

public import SarnakK.SignBridgeMerge

/-!
# From a single sample count to mixed Gowers control
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [Nonempty ι]

theorem PairMix.diagonal_le {μ : ι → Law G} {δ : ℝ} {f : G → ℂ}
    (hm : PairMix μ δ) (hδ : 0 ≤ δ) (hf : UnitTest f) (n : ℕ) :
    (diagonal (uniform ι) μ (n+1) f)^(2^cost (n+1)) ≤
      gowersPower (rank n + rank n) f + loss (n+1) * toll ι δ := by
  have he : rank (n+1) = rank n + rank n + 1 := by rw [rank_succ,add_assoc]
  simpa only [block,diagonal,List.append_nil,he,mixed_uniform] using
    hm.concatenate hδ hf (n+1) []

omit [Fintype G] in
theorem diff_difference (μ ν : Law G) (F : G → ℝ) :
    (diff μ).avg (fun u => (diff ν).avg fun v => F (u-v)) =
      μ.avg fun a => ν.avg fun b => μ.avg fun x => ν.avg fun y =>
        F ((x-y) + -(a-b)) := by
  simp only [diff,Law.pair_avg]
  rw [Law.swap]
  refine Law.congr _ fun a => ?_
  have hs (x : G) : ν.avg (fun y => ν.avg fun b => F (x-a-(y-b))) =
      ν.avg fun b => ν.avg fun y => F (x-a-(y-b)) := Law.swap _ _ _
  conv_lhs => arg 2; ext x; rw [hs]
  rw [Law.swap]
  refine Law.congr _ fun b => Law.congr _ fun x => Law.congr _ fun y => ?_
  congr 1
  abel

def fibreCount (θ : Law G) (t : G) : ℕ :=
  (Finset.univ.filter fun z => θ.atIndex z = t).card

omit [AddCommGroup G] in
theorem avg_fibres (θ : Law G) (F : G → ℝ) :
    θ.avg F = (∑ t, (fibreCount θ t : ℝ) * F t) / Fintype.card θ.Index := by
  rw [Law.avg,Fintype.expect_eq_sum_div_card]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ θ.atIndex]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold fibreCount
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun z hz => congrArg F (Finset.mem_filter.mp hz).2

theorem avg_count_le (θ : Law G) (F : G → ℝ) {δ : ℝ} (hF : ∀ t, 0 ≤ F t)
    (hc : ∀ t, (fibreCount θ t : ℝ) * Fintype.card G ≤ (1+δ) * Fintype.card θ.Index) :
    θ.avg F ≤ (1+δ) * (uniform G).avg F := by
  rw [avg_fibres,uniform_avg,Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity),Finset.sum_mul,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  simpa only [mul_right_comm _ (F t)] using mul_le_mul_of_nonneg_right (hc t) (hF t)

omit [Fintype ι] [Nonempty ι] in
theorem pairMix_of_count {μ : ι → Law G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i j, i ≠ j → ∀ t,
      (fibreCount ((μ i).pair (μ j) (·-·)) t : ℝ) * Fintype.card G ≤
        (1+δ) * Fintype.card ((μ i).pair (μ j) (·-·)).Index) :
    PairMix μ (2 * δ) := by
  intro i j hij F hF
  rw [diff_difference]
  have hu : (uniform G).avg F ≤ 1 :=
    (Law.mono _ (g := fun _ => (1:ℝ)) fun t =>
      (le_abs_self _).trans (hF t)).trans_eq (Law.const _ _)
  refine (Law.mono (μ i) (g := fun _ => (uniform G).avg F + 2*δ)
    fun a => ?_).trans_eq (Law.const _ _)
  refine (Law.mono (μ j) (g := fun _ => (uniform G).avg F + 2*δ)
    fun b => ?_).trans_eq (Law.const _ _)
  have he := avg_count_le _ (fun t => F (t + -(a-b)) + 1)
    (fun t => by linarith [(abs_le.mp (hF (t + -(a-b)))).1]) (hc i j hij)
  rw [Law.add_const,Law.pair_avg,Law.add_const,uniform_shift] at he
  nlinarith

end SarnakK.DifferenceLaw
