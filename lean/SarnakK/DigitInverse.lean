module

public import SarnakK.DigitMap
public import SarnakK.IntervalLift
public import SarnakK.ShortTransfer

/-!
# Applying an interval inverse theorem on number-field boxes

Only the inverse result on one interval is a parameter. Number that
interval from zero, normalize by all supported cubes, and absorb the
index translation and the conjugation convention into the test family.
The number-field argument uses the exact same complexity index after
restriction. Identifying the one-dimensional test family with a cited
nilsequence class remains an application condition.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

def intSegment (N : ℕ) := Finset.Ico (0 : ℤ) (N : ℤ)

theorem card_intSegment (N : ℕ) : (intSegment N).card = N := by
  simp [intSegment, Int.card_Ico]

/-- Qualitative, real-valued specialization. At order two the source
is ordinary Fourier analysis. The other orders use an interval inverse
theorem for the specified family W. -/
def IntervalInverse (W : ℕ → Set (ℤ → ℂ)) (s : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ g : ℤ → ℝ, (∀ x, |g x| ≤ 1) →
      η ≤ boxUniformity (intSegment N) s g →
      ∃ w ∈ W k, (∀ t, ‖w t‖ ≤ 1) ∧
        δ ≤ ‖𝔼 t ∈ intSegment N, (g t : ℂ) * w t‖

variable {K : Type} [Field K] [NumberField K]

/-- The same global list works at all lengths. The zero test handles
words below the threshold without a choice depending on the residue. -/
def pulledTests (e : Coordinates K) (W : ℕ → Set (ℤ → ℂ))
    (k : ℕ) : Set (𝓞 K → ℂ) :=
  {v | v = 0 ∨ ∃ H : ℕ, ∃ w ∈ W k, v = fun x => w (digitMap e H x)}

private theorem code_count (e : Coordinates K) (s : ℕ) {H : ℕ} (hH : 0 < H) :
    (cubesIn (intSegment ((4 * H) ^ Module.finrank ℚ K)) s).card ≤
      (4 * (s+1)) ^ (Module.finrank ℚ K * (s+1)) * (cubesIn (cube e H) s).card := by
  let d := Module.finrank ℚ K
  let N := (4 * H) ^ d
  have hcard : (cubesIn (intSegment N) s).card ≤ N ^ (s+1) := by
    refine (Finset.card_le_univ _).trans ?_
    simp [Fintype.card_fun, card_intSegment, pow_succ, mul_comm]
  refine hcard.trans ?_
  unfold N
  rw [← pow_mul, mul_pow, mul_pow (4 : ℕ) (s+1), mul_assoc]
  exact Nat.mul_le_mul_left _ (cubesIn_scale_le e s H hH)

private theorem code_pairing {G : Type} [AddCommGroup G] {B : Finset G} {ρ : G →+ ℤ}
    (hB : PreservesDiff B ρ) {N : ℕ} (hρ : ∀ x ∈ B, ρ x ∈ intSegment N)
    (f : G → ℝ) (w : ℤ → ℂ) :
    (∑ t ∈ intSegment N, ((extendZero B ρ (fun x => (f x : ℂ)) t).re : ℂ) * w t) =
      ∑ x ∈ B, (f x : ℂ) * w (ρ x) := by
  calc
    _ = ∑ t ∈ B.image ρ, ((extendZero B ρ (fun x => (f x : ℂ)) t).re : ℂ) * w t := by
      symm
      refine Finset.sum_subset (Finset.image_subset_iff.mpr hρ) fun t _ ht => ?_
      have hz : extendZero B ρ (fun x => (f x : ℂ)) t = 0 := by
        by_contra hn
        exact ht (Finset.mem_image.mpr (extendZero_support hn))
      simp [hz]
    _ = _ := by
      rw [Finset.sum_image hB.injOn]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [extendZero_apply hB _ hx, Complex.ofReal_re]

private theorem retain_threshold {u v a b C η : ℝ} {p : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hC : 0 < C)
    (hab : b ≤ C * a) (he : b * v ^ p = a * u ^ p)
    (hv : 0 ≤ v) (hη : 0 < η) (hu : η ≤ u) :
    (η ^ p / C) ^ ((p : ℝ)⁻¹) ≤ v := by
  have hh : η ^ p / C ≤ v ^ p := by
    rw [div_le_iff₀ hC, mul_comm _ C]
    apply le_of_mul_le_mul_left _ ha
    calc
      a * η ^ p ≤ a * u ^ p := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hη.le hu p) ha.le
      _ = b * v ^ p := he.symm
      _ ≤ C * a * v ^ p := mul_le_mul_of_nonneg_right hab (pow_nonneg hv p)
      _ = a * (C * v ^ p) := by ring
  by_contra! h
  have h' := pow_lt_pow_left₀ h hv hp.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hp.ne'] at h'
  exact h'.not_ge hh

/-- The loss in the inverse threshold depends only on degree and order.
There is no dependence on the integer side, site or observed word. -/
theorem box_inverse_of_interval (e : Coordinates K) {s : ℕ} (hs : 2 ≤ s)
    {W : ℕ → Set (ℤ → ℂ)} (hi : IntervalInverse W s) (η : ℝ) (hη : 0 < η) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℕ in atTop,
      ∀ f : 𝓞 K → ℝ, (∀ x, |f x| ≤ 1) →
        η ≤ boxUniformity (cube e H) s f →
        ∃ v ∈ pulledTests e W k, (∀ x, ‖v x‖ ≤ 1) ∧
          δ ≤ ‖𝔼 x ∈ cube e H, (f x : ℂ) * v x‖ := by
  let d := Module.finrank ℚ K
  let N (H : ℕ) := (4*H) ^ d
  let C := (((4*(s+1)) ^ (d*(s+1)) : ℕ) : ℝ)
  have hC : 0 < C := by unfold C; positivity
  let p := (2 : ℕ) ^ s
  let θ := (η ^ p / C) ^ ((p : ℝ)⁻¹)
  have ht : 0 < θ := by unfold θ; positivity
  obtain ⟨k, δ, hδ, hdet⟩ := hi θ ht
  have hgrow : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (f := fun H : ℕ => H) (fun H => ?_) tendsto_id
    have hd : 0 < d := Module.finrank_pos
    exact (show H ≤ 4*H by omega).trans (Nat.le_self_pow hd.ne' (4*H))
  refine ⟨k, δ, hδ, ?_⟩
  filter_upwards [hgrow.eventually hdet, eventually_gt_atTop (0 : ℕ)] with H hh hH
  intro f hf hu
  let B := cube e H
  let ρ := digitMap e H
  let g (t : ℤ) := (extendZero B ρ (fun x => (f x : ℂ)) t).re
  have hg (t : ℤ) : |g t| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans (extendZero_norm_le _ (fun x _ => ?_) _)
    simpa using hf x
  have hρ : ∀ x ∈ B, ρ x ∈ intSegment (N H) := fun _ hx => digit_mem e hH hx
  have hb := digit_preserves e hH
  have hN : 0 < N H := by unfold N; positivity
  have hcard : 0 < B.card := by unfold B; rw [card_cube]; positivity
  have hs' : 0 < s := by omega
  have hpow := interval_normalization hb hN hρ s hs' f
  have hcount : ((cubesIn (intSegment (N H)) s).card : ℝ) ≤
      C * ((cubesIn B s).card : ℝ) := by
    unfold C
    exact_mod_cast code_count e s hH
  have hpos : 0 < ((cubesIn B s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty (Finset.card_pos.mp hcard) s)
  have hθ : θ ≤ boxUniformity (intSegment (N H)) s g :=
    retain_threshold (p := p) (by unfold p; positivity) hpos hC hcount hpow
      (boxUniformity_nonneg _ hs' _) hη hu
  obtain ⟨w, hw, hw', hwg⟩ := hh g hg hθ
  refine ⟨fun x => w (ρ x), Or.inr ⟨H, w, hw, rfl⟩, fun x => hw' _, hwg.trans ?_⟩
  have hsize : B.card ≤ (intSegment (N H)).card := by
    have hcard' : (B.image ρ).card = B.card := Finset.card_image_of_injOn hb.injOn
    rw [← hcard']
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hρ)
  unfold g
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, code_pairing hb hρ,
    norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hcard)
    (by exact_mod_cast hsize)

theorem detection_of_interval (e : Coordinates K) {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ s : ℕ, 2 ≤ s → IntervalInverse W s) :
    DetectsLargeBoxes e (pulledTests e W) := by
  intro s hs η hη
  obtain ⟨k, δ, hδ, ht⟩ := box_inverse_of_interval e hs (hi s hs) η hη
  refine ⟨k, δ, hδ, ?_⟩
  filter_upwards [ht] with H hH
  intro n hu
  rw [abs_of_nonneg (boxUniformity_nonneg _ (by omega) _)] at hu
  obtain ⟨v,hv,hv',h⟩ := hH _ (fun x => abs_weight_le_one .liouville (n+x)) hu
  refine ⟨⟨v,hv,hv'⟩, ?_⟩
  rw [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast] at h
  exact h

theorem shortBoxInput_of_interval (e : Coordinates K) {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ s : ℕ, 2 ≤ s → IntervalInverse W s)
    (hmax : MaximalTestDecay e (pulledTests e W)) : ShortBoxInput e :=
  shortBoxInput_of_tests (detection_of_interval e hi) hmax

/-- The dictionary form of detection chooses a common index for every
entry, even when the number of words changes with the prime scale. -/
theorem dictionary_detection_of_interval (e : Coordinates K) {s : ℕ} (hs : 2 ≤ s)
    {W : ℕ → Set (ℤ → ℂ)} (hi : IntervalInverse W s) {J : ℕ → Type}
    {P : ℕ → ℕ} (hp : Tendsto P atTop atTop) (f : ∀ n, J n → 𝓞 K → ℝ)
    (hf : ∀ᶠ n in atTop, ∀ j x, |f n j x| ≤ 1) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, ∀ᶠ n in atTop, ∀ j,
      ∃ ψ ∈ pulledTests e W k, (∀ x, ‖ψ x‖ ≤ 1) ∧
        (η ≤ boxUniformity (cube e (P n)) s (f n j) →
          δ ≤ ‖𝔼 x ∈ cube e (P n), (f n j x : ℂ) * ψ x‖) := by
  intro η hη
  obtain ⟨k,δ,hδ,ht⟩ := box_inverse_of_interval e hs hi η hη
  refine ⟨δ,hδ,k,?_⟩
  filter_upwards [hp.eventually ht, hf] with n htest hbound
  intro j
  by_cases h : η ≤ boxUniformity (cube e (P n)) s (f n j)
  · obtain ⟨v,hv,hv',hgood⟩ := htest _ (hbound j) h
    exact ⟨v,hv,hv',fun _ => hgood⟩
  · exact ⟨0,Or.inl rfl,by simp,fun h' => (h h').elim⟩

end SarnakK
