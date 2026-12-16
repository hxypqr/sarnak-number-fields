module

public import SarnakK.PrefixBridgeSuffix
public import SarnakK.LawEntropyLimit
public import SarnakK.LawEntropySelect

/-!
# A single tolerance for all errors at the two observation levels

The mixed fit is continuous at zero. A small common tolerance for
the initial word, inverse quotas and inverse slow scale is sufficient,
uniformly in the stopping time of a regular entropy run.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField EntropyScale RecordFit
open scoped Classical BigOperators

def prefixTolerance (η κ ξ C δ : ℝ) : ℝ :=
  let X := ξ * (Real.exp 1 * (Real.sqrt δ + δ))^2
  mixedCost η (12 * δ) (κ * δ) X X + (456 * δ + 36000 * C * δ)

theorem prefix_tolerance (η κ ξ C : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/12 ∧ 12 * δ ≤ ε ∧ prefixTolerance η κ ξ C δ ≤ ε := by
  have he : Continuous (prefixTolerance η κ ξ C) := by
    unfold prefixTolerance mixedCost wordCost
    fun_prop
  have hx : Tendsto (prefixTolerance η κ ξ C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ha := (he.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
    simpa [prefixTolerance,mixedCost,wordCost] using ha.tendsto
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := (hp.and
    (((eventually_le_nhds (by norm_num : (0:ℝ) < 1/12)).filter_mono nhdsWithin_le_nhds).and
      (((eventually_le_nhds (by positivity : 0 < ε/12)).filter_mono nhdsWithin_le_nhds).and
      (hx.eventually (eventually_le_nhds h))))).exists
  exact ⟨δ,hδ,h₁,by linarith only [h₂],h₃⟩

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {B : EntropyPlan K} {u : ℝ} (F : EntropyRun A B (depth u))

theorem EntropySchedule.bound_nonneg {n : ℕ} (H : EntropySchedule e R U n)
    {m : ℕ} (hm : m ≤ n) (E : ℝ) : 0 ≤ H.bound (Real.sqrt E) m := by
  exact mul_nonneg (Finset.prod_nonneg fun _ h => zero_le_one.trans
    (H.growth _ ((Finset.mem_range.mp h).trans_le hm))) (add_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ h => H.nonneg _ ((Finset.mem_range.mp h).trans_le hm)))

set_option maxHeartbeats 1400000 in
theorem EntropyRun.prefix_error (h : B.Regular u)
    {S : EntropySlots K} {J : ℕ} {M : ℝ} (D : PrefixSuffix S J M)
    {η κ ξ C δ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ) (hC : 0 ≤ C)
    (hm : M⁻¹ ≤ δ) (ht : total u ≤ δ) (hs : ∑ s, (S.v s)⁻¹ ≤ δ)
    (m : ℕ) (hm' : m ≤ depth u) :
    mixedCost η (12 * ∑ s, (S.v s)⁻¹) (κ / S.v D.last)
      (ξ * (F.schedule.bound (Real.sqrt δ) (depth u))^2)
      (ξ * (F.schedule.bound (Real.sqrt δ) m)^2) +
        (456 * M⁻¹ + 36000 * C * M⁻¹) ≤ prefixTolerance η κ ξ C δ := by
  have hlast : κ / S.v D.last ≤ κ * δ := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hs) hκ
    exact Finset.single_le_sum (fun s _ => inv_nonneg.mpr (S.mass_pos s).le)
      (Finset.mem_univ D.last)
  have hbound (k : ℕ) (hk : k ≤ depth u) :
      (F.schedule.bound (Real.sqrt δ) k)^2 ≤ (Real.exp 1 * (Real.sqrt δ + δ))^2 :=
    pow_le_pow_left₀ (F.schedule.bound_nonneg hk δ)
      ((F.error_bound h k hk δ).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ht) (Real.exp_pos _).le)) 2
  have h₁ := hbound _ hm'
  have h₂ := hbound _ le_rfl
  unfold prefixTolerance mixedCost wordCost
  dsimp only
  gcongr

end SarnakK.OrdinaryLaw
