module

public import SarnakK.DigitInverse

/-!
# An interval inverse theorem at cofinally many orders suffices

Embed a nonempty interval in the cyclic group of twice its length.
The norm of its indicator is at least its density at every order.
Consequently changing the order costs at most a factor of two,
independently of how far the orders are apart.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped Classical BigOperators

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype H]
    {B : Finset G} {ρ : G →+ H}

theorem zero_extension_ratio (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℝ) :
    gowersPower n (extendZero B ρ (fun x => (f x : ℂ))) =
      gowersPower n (extendZero B ρ (fun _ => (1 : ℂ))) *
        boxUniformity B (n+1) f ^ (2 ^ (n+1) : ℕ) := by
  have hi := gowersPower_extendZero_eq hB n (fun _ => 1)
  simp only [Complex.ofReal_one, Finset.prod_const_one, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hi
  rw [gowersPower_extendZero_eq hB, hi, boxUniformity_pow B (Nat.succ_pos _) f]
  by_cases h : cubesIn B (n+1) = ∅
  · simp [h]
  have hc : ((cubesIn B (n+1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)).ne'
  field_simp

theorem zero_extension_lower (hB : PreservesDiff B ρ) (n : ℕ) (f : G → ℝ) :
    (B.card / (Fintype.card H : ℝ) * boxUniformity B (n+1) f) ^ (2 ^ (n+1) : ℕ) ≤
      gowersPower n (extendZero B ρ (fun x => (f x : ℂ))) := by
  rw [zero_extension_ratio hB, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (boxUniformity_nonneg _ (Nat.succ_pos _) _) _)
  refine le_gowersPower_of_le (by positivity) (Nat.zero_le n) ?_
  rw [gowersPower,Fintype.expect_eq_sum_div_card,extendZero_sum hB]
  simp

theorem uniformity_order_compare (hB : PreservesDiff B ρ) {s t : ℕ}
    (hs : 0 < s) (hst : s ≤ t) (f : G → ℝ) :
    B.card / (Fintype.card H : ℝ) * boxUniformity B s f ≤ boxUniformity B t f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hs.trans_le hst).ne'
  apply le_of_pow_le_pow_left₀ (by positivity : (2^(n+1) : ℕ) ≠ 0)
    (boxUniformity_nonneg _ (Nat.succ_pos _) _)
  exact (le_gowersPower_of_le
    (mul_nonneg (by positivity) (boxUniformity_nonneg B (Nat.succ_pos m) f))
    (Nat.le_of_succ_le_succ hst) (zero_extension_lower hB m f)).trans
    (gowersPower_extendZero_le_boxUniformity hB n f)

theorem interval_order_compare {N s t : ℕ} (hN : 0 < N)
    (hs : 0 < s) (hst : s ≤ t) (f : ℤ → ℝ) :
    boxUniformity (intSegment N) s f / 2 ≤ boxUniformity (intSegment N) t f := by
  let : NeZero (2*N) := ⟨by positivity⟩
  let σ := (Int.castRingHom (ZMod (2*N))).toAddMonoidHom
  have hI : PreservesDiff (intSegment N) σ := by
    intro x hx y hy z hz w hw he
    simp only [intSegment, Finset.mem_Ico] at hx hy hz hw
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x-y) (z-w) (2*N)).mp he
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm
  have h := uniformity_order_compare hI hs hst f
  rw [card_intSegment,ZMod.card,Nat.cast_mul,Nat.cast_ofNat] at h
  have hpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  exact le_trans (le_of_eq (by field_simp)) h

theorem IntervalInverse.of_higher {W : ℕ → Set (ℤ → ℂ)} {s t : ℕ}
    (ht : IntervalInverse W t) (hs : 0 < s) (hst : s ≤ t) : IntervalInverse W s := by
  intro η hη
  obtain ⟨k,δ,hδ,h⟩ := ht (η/2) (half_pos hη)
  refine ⟨k,δ,hδ,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hN hpos f hf hu
  exact hN f hf ((div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2)).trans
    (interval_order_compare hpos hs hst f))

theorem inverse_of_cofinal {W : ℕ → Set (ℤ → ℂ)}
    (h : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t) :
    ∀ s : ℕ, 2 ≤ s → IntervalInverse W s := by
  intro s hs
  obtain ⟨t,hst,ht⟩ := h s
  exact ht.of_higher (by omega) hst

end SarnakK
