module

public import SarnakK.SlotCRT

/-!
# The reciprocal budget for the two slot ranges

Slot numbers start at zero. Thus the first hk slots are exactly those
with index less than hk. The bound is uniform over all subsets, including
ones that change with u.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open Filter Topology
open scoped BigOperators Classical NumberField

def slotCount (u : ℝ) : ℕ := ⌈100 * u⌉₊ * ⌈5 * Real.log u⌉₊

def prefixSize (u : ℝ) : ℕ := ⌈100 * Real.log u⌉₊ * ⌈5 * Real.log u⌉₊

def quota (u : ℝ) (i : ℕ) : ℝ :=
  if i < prefixSize u then (Real.log u)^10 else (slotCount u : ℝ)^6

theorem slotCount_lower {u : ℝ} (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) :
    u ≤ (slotCount u : ℝ) := by
  rw [slotCount, Nat.cast_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ?_)
  · exact (show u ≤ 100 * u by linarith only [hu]).trans (Nat.le_ceil _)
  · exact (show 1 ≤ 5 * Real.log u by linarith only [hl]).trans (Nat.le_ceil _)

theorem prefixSize_upper {u : ℝ} (hl : 1 ≤ Real.log u) :
    (prefixSize u : ℝ) ≤ 606 * (Real.log u)^2 := by
  have h : 0 < Real.log u := zero_lt_one.trans_le hl
  have hh : (⌈100 * Real.log u⌉₊ : ℝ) ≤ 101 * Real.log u := by
    linarith only [hl, Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * Real.log u)]
  have hk : (⌈5 * Real.log u⌉₊ : ℝ) ≤ 6 * Real.log u := by
    linarith only [hl, Nat.ceil_lt_add_one (by positivity : 0 ≤ 5 * Real.log u)]
  rw [prefixSize, Nat.cast_mul]
  refine (mul_le_mul hh hk (by positivity) (by positivity)).trans_eq ?_
  ring

theorem quota_pos {u : ℝ} (hu : 1 ≤ u) (hl : 1 ≤ Real.log u) (i : ℕ) :
    0 < quota u i := by
  have h : 0 < (slotCount u : ℝ) := zero_lt_one.trans_le (hu.trans (slotCount_lower hu hl))
  have h' : 0 < Real.log u := zero_lt_one.trans_le hl
  unfold quota
  split <;> positivity

theorem slot_scale_bound {u : ℝ} (hu : 1 ≤ u) (hl : 1 ≤ Real.log u)
    {S : Type} [Fintype S] (σ : S → ℕ) (hσ : Function.Injective σ)
    (hs : ∀ s, σ s < slotCount u) :
    ∑ s, (quota u (σ s))⁻¹ ≤ 606 / (Real.log u)^8 + 1 / (slotCount u : ℝ)^5 := by
  have hlog : 0 < Real.log u := zero_lt_one.trans_le hl
  have hn : 0 < (slotCount u : ℝ) := zero_lt_one.trans_le (hu.trans (slotCount_lower hu hl))
  let P (s : S) := σ s < prefixSize u
  have count (t : Finset S) (n : ℕ) (ht : ∀ s ∈ t, σ s < n) : (t.card : ℝ) ≤ n := by
    have h : t.card ≤ (Finset.range n).card := Finset.card_le_card_of_injOn σ
      (by intro s h; exact Finset.mem_range.mpr (ht s h)) hσ.injOn
    rw [Finset.card_range] at h
    exact Nat.cast_le.mpr h
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  apply add_le_add
  · let t := Finset.univ.filter P
    have h : (t.card : ℝ) ≤ prefixSize u :=
      count t _ (fun _ hs' => (Finset.mem_filter.mp hs').2)
    calc
      _ = ∑ _s ∈ t, ((Real.log u)^10)⁻¹ := by
        refine Finset.sum_congr rfl fun s ht => ?_
        rw [quota, ite_eq_left (show σ s < prefixSize u from (Finset.mem_filter.mp ht).2)]
      _ = (t.card : ℝ) * ((Real.log u)^10)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 606 * (Real.log u)^2 * ((Real.log u)^10)⁻¹ :=
        mul_le_mul_of_nonneg_right (h.trans (prefixSize_upper hl)) (by positivity)
      _ = _ := by
        rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
        ring
  · let t := Finset.univ.filter (fun s => ¬ P s)
    have h : (t.card : ℝ) ≤ slotCount u := count t _ (fun s _ => hs s)
    calc
      _ = ∑ _s ∈ t, ((slotCount u : ℝ)^6)⁻¹ := by
        refine Finset.sum_congr rfl fun s ht => ?_
        rw [quota, ite_eq_right (show ¬ σ s < prefixSize u from (Finset.mem_filter.mp ht).2)]
      _ = (t.card : ℝ) * ((slotCount u : ℝ)^6)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (slotCount u : ℝ) * ((slotCount u : ℝ)^6)⁻¹ :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
        ring

theorem slot_scale_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ {S : Type} [Fintype S] (σ : S → ℕ), Function.Injective σ →
      (∀ s, σ s < slotCount u) → ∑ s, (quota u (σ s))⁻¹ < ε := by
  have hlog : Tendsto (fun u : ℝ => 1 / Real.log u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hu : Tendsto (fun u : ℝ => 1 / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (fun u : ℝ => 606 / (Real.log u)^8 + 1 / u^5) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((hlog.pow 8).const_mul (606 : ℝ)).add (hu.pow 5)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), ht.eventually (gt_mem_nhds hε)]
    with u hu' hl h
  intro S _ σ hσ hs
  refine (slot_scale_bound hu' hl σ hσ hs).trans_lt (lt_of_le_of_lt ?_ h)
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (slotCount_lower hu' hl) 5))

/-- Uniform vanishing on complete periods at the prescribed scales.
The prime cells, public modulus and residue targets can change with u.
For divisibility at the start itself all targets are zero. -/
theorem period_mark_uniform (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ {S : Type} [Fintype S] [DecidableEq S]
      {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
      {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
      [∀ s j, Nontrivial (I s j)] (σ : S → ℕ), Function.Injective σ →
      (∀ s, σ s < slotCount u) → ∀ (q : Ideal (𝓞 K)) (p : Labels J I → Ideal (𝓞 K))
      [∀ l, Fintype (𝓞 K ⧸ p l)] [Fintype (𝓞 K ⧸ (q ⊓ ⨅ l, p l))]
      (hinj : Function.Injective p) (hprime : ∀ l, (p l).IsPrime) (hpos : ∀ l, p l ≠ ⊥)
      (hq : ∀ l, IsCoprime q (p l)) (a : 𝓞 K ⧸ q)
      (b : S → Bool) (x : ∀ s, J s → ℝ) (r : ∀ s j i, 𝓞 K ⧸ p ⟨s, ⟨j, i⟩⟩),
      (∀ s j, 0 < x s j) → (∀ s, quota u (σ s) ≤ ∑ j, cellMass (I s) (x s) j) →
      (∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s, ⟨j, i⟩⟩) : ℝ)) →
      (∀ s j i, (Ideal.absNorm (p ⟨s, ⟨j, i⟩⟩) : ℝ) ≤ 2 * x s j) →
      (∀ s, b s = true → ∀ j, cellMass (I s) (x s) j ≤ (quota u (σ s))⁻¹) →
      let crt := IdealLaw.crt q p hq (label_coprime p hinj hprime hpos)
      (𝔼 n : {n // (crt n).1 = a},
        ((∏ s, slot (b s) (slotWeights (I s) (x s)) (r s)
          (fun j i => (crt n.val).2 ⟨s, ⟨j, i⟩⟩)) - 1)^2) < ε := by
  have hδ : 0 < min (1/12 : ℝ) (ε/12) := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), slot_scale_uniform _ hδ]
    with u hu hl h
  intro S _ _ J _ _ I _ _ _ σ hσ hs q p _ _ hinj hprime hpos hq a b x r hx hm hlo hhi hc
  obtain ⟨hsmall, he⟩ := lt_min_iff.mp (h σ hσ hs)
  refine (period_mark_variance q p hinj hprime hpos hq a b x r
    (fun s => quota u (σ s)) (fun s => quota_pos hu hl (σ s)) hx hm hlo hhi hc
      hsmall.le).trans_lt ?_
  linarith only [he]

end SarnakK.CellLaw
