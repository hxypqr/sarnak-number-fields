module

public import SarnakK.FractionalSign

/-!
# Translation of the empirical ordinary law

At scale R the empirical time of n is n/R. Translation moves this time
by i/R, whereas in the limiting action the time is fixed. Uniform
continuity controls the first error and the Jordan window estimate
controls the boundary. The resulting bound is uniform over the entire
bounded arithmetic observable, including the sign process and residues.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped NumberField BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
  (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

/-- The time weight can include a continuous cutoff times the reciprocal
archimedean norm, extended by zero away from the cutoff. -/
def timeAverage (a : (Fin (Module.finrank ℚ K) → ℝ) → ℝ) (u : 𝓞 K → ℝ) (R : ℝ) : ℝ :=
  (∑ n ∈ region e Ω R, a (pt e R n) * u n) / R ^ Module.finrank ℚ K

private theorem time_dist {R : ℝ} (hR : 0 < R) (n i : 𝓞 K) :
    dist (pt e R n) (pt e R (n+i)) = ‖fun j => (e i j : ℝ)‖ / R := by
  have hd : pt e R (n+i) - pt e R n = R⁻¹ • (fun j => (e i j : ℝ)) := by
    funext j
    simp only [Pi.sub_apply, pt, map_add, Pi.add_apply, Int.cast_add,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [dist_comm, dist_eq_norm, hd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    div_eq_mul_inv, mul_comm]

variable (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
  {a : (Fin (Module.finrank ℚ K) → ℝ) → ℝ} {A : ℝ}
  (hA : 0 < A) (ha : ∀ t, |a t| ≤ A) (hc : UniformContinuous a)

include hΩ hb hA ha hc

/-- Freeze time while translating the arithmetic data. The bounded
observable may even be chosen after the scale is known. -/
theorem time_shift_uniform (i : 𝓞 K) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u : 𝓞 K → ℝ, (∀ n, |u n| ≤ B) →
      |timeAverage e Ω a (fun n => u (n+i)) R - timeAverage e Ω a u R| ≤ ε := by
  obtain ⟨C, hC, hcount⟩ := region_card_bound e Ω hΩ
  let η := ε / 2 / (C * B)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hc η hη
  let L := ‖fun j => (e i j : ℝ)‖
  have hAB := mul_pos hA hB
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (L / δ), hcount,
    region_shift e Ω hΩ hb i _ (div_pos (half_pos hε) hAB)] with R hR hbig hcard hshift
  intro u hu
  let V := R ^ Module.finrank ℚ K
  have hV : 0 < R ^ Module.finrank ℚ K := pow_pos hR _
  let S := region e Ω R
  let g (n : 𝓞 K) := a (pt e R n) * u n
  have hmove (n : 𝓞 K) : |a (pt e R n) - a (pt e R (n+i))| ≤ η := by
    have hd : dist (pt e R n) (pt e R (n+i)) < δ := by
      rw [time_dist e hR, div_lt_iff₀ hR, mul_comm]
      exact (div_lt_iff₀ hδ).mp hbig
    simpa only [Real.dist_eq] using (hclose hd).le
  have hboundary : |(∑ n ∈ S, g (n+i)) - ∑ n ∈ S, g n| ≤ ε / 2 * V := by
    have h := hshift (fun n => g n / (A * B)) (fun n => by
      unfold g
      rw [abs_div, abs_of_pos hAB, div_le_one hAB, abs_mul]
      exact mul_le_mul (ha _) (hu _) (abs_nonneg _) hA.le)
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hAB,
      div_le_iff₀ hAB] at h
    refine h.trans_eq ?_
    unfold V
    field_simp
  have htime : |(∑ n ∈ S, a (pt e R n) * u (n+i)) - ∑ n ∈ S, g (n+i)| ≤ ε / 2 * V := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ S, η * B := by
        refine Finset.sum_le_sum fun n _ => ?_
        unfold g
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hmove n) (hu _) (abs_nonneg _) hη.le
      _ = (S.card : ℝ) * (η * B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * V * (η * B) := mul_le_mul_of_nonneg_right hcard (mul_pos hη hB).le
      _ = ε / 2 * V := by unfold η; field_simp
  unfold timeAverage
  rw [← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV]
  exact (abs_sub_le _ (∑ n ∈ S, g (n+i)) _).trans
    ((add_le_add htime hboundary).trans_eq (by unfold V; ring))

theorem time_shift (i : 𝓞 K) (u : 𝓞 K → ℝ) {B : ℝ} (hB : 0 < B) (hu : ∀ n, |u n| ≤ B) :
    Tendsto (fun R => timeAverage e Ω a (fun n => u (n+i)) R - timeAverage e Ω a u R)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [time_shift_uniform e Ω hΩ hb hA ha hc i hB (half_pos hε)] with R h
  rw [Real.dist_eq, sub_zero]
  exact (h u hu).trans_lt (half_lt_self hε)

/-- The entire K-indexed sign process and the residue are translated
together. The ideal need not be principal. -/
theorem orbit_shift (I : Ideal (𝓞 K)) (i : 𝓞 K)
    (f : (𝓞 K ⧸ I) → (K → ℝ) → ℝ) {B : ℝ} (hB : 0 < B)
    (hf : ∀ n, |f (Ideal.Quotient.mk I n) (orbit n)| ≤ B) :
    Tendsto (fun R =>
      timeAverage e Ω a (fun n => f (Ideal.Quotient.mk I n + Ideal.Quotient.mk I i)
        (translate i (orbit n))) R -
      timeAverage e Ω a (fun n => f (Ideal.Quotient.mk I n) (orbit n)) R)
      atTop (𝓝 0) := by
  simpa only [map_add, orbit_translate] using time_shift e Ω hΩ hb hA ha hc i
    (fun n => f (Ideal.Quotient.mk I n) (orbit n)) hB hf

/-- Given convergence of the cylinder integrals, their limits satisfy
the translation identity. No stationarity is assumed of the limit. -/
theorem stationary_cylinder {X J : Type} [MeasurableSpace X] (μ : Measure X)
    (time : X → Fin (Module.finrank ℚ K) → ℝ) (I : Ideal (𝓞 K))
    (z : X → (𝓞 K ⧸ I)) (signs : X → K → ℝ)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (i : 𝓞 K) (d : J → K)
    (g : (𝓞 K ⧸ I) → (J → ℝ) → ℝ) {B : ℝ} (hB : 0 < B)
    (hg : ∀ n, |g (Ideal.Quotient.mk I n) (fun j => orbit n (d j))| ≤ B)
    (hlim : ∀ b : 𝓞 K ⧸ I, ∀ r : J → K,
      Tendsto (fun k => timeAverage e Ω a (fun n =>
        g (Ideal.Quotient.mk I n + b) (fun j => orbit n (r j))) (R k)) atTop
        (𝓝 (∫ y, a (time y) * g (z y + b) (fun j => signs y (r j)) ∂μ))) :
    (∫ y, a (time y) * g (z y + Ideal.Quotient.mk I i)
      (fun j => signs y (d j + (i : K))) ∂μ) =
    ∫ y, a (time y) * g (z y) (fun j => signs y (d j)) ∂μ := by
  have ht := (hlim (Ideal.Quotient.mk I i) (fun j => d j + (i : K))).sub (hlim 0 d)
  simp only [add_zero] at ht
  have hs := (orbit_shift e Ω hΩ hb hA ha hc I i
    (fun b x => g b (fun j => x (d j))) hB hg).comp hR
  exact sub_eq_zero.mp (tendsto_nhds_unique ht hs)

/-- On every finite ideal quotient, the time-weighted residue marginal
is asymptotically uniform, without dividing by the mass of the window. -/
theorem time_residue (I : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ I)] (g : (𝓞 K ⧸ I) → ℝ) :
    Tendsto (fun R =>
      timeAverage e Ω a (fun n => g (Ideal.Quotient.mk I n)) R -
      timeAverage e Ω a (fun _ => 1) R * (𝔼 z, g z)) atTop (𝓝 0) := by
  let B := 1 + ∑ z, |g z|
  have hB : 0 < B := by unfold B; positivity
  let u (n : 𝓞 K) := g (Ideal.Quotient.mk I n)
  have hu (n) : |u n| ≤ B :=
    (Finset.single_le_sum (f := fun z => |g z|) (fun z _ => abs_nonneg _)
      (Finset.mem_univ (Ideal.Quotient.mk I n))).trans (le_add_of_nonneg_left zero_le_one)
  let v (z : 𝓞 K ⧸ I) := Quotient.out z
  have hv (z : 𝓞 K ⧸ I) : Ideal.Quotient.mk I (v z) = z := Ideal.Quotient.mk_out z
  have he (n : 𝓞 K) : (𝔼 z, u (n + v z)) = 𝔼 z, g z := by
    simp only [u, map_add, hv]
    exact Fintype.expect_equiv (Equiv.addLeft (Ideal.Quotient.mk I n)) _ _ (fun _ => rfl)
  let Δ (z : 𝓞 K ⧸ I) (R : ℝ) :=
    timeAverage e Ω a u R - timeAverage e Ω a (fun n => u (n + v z)) R
  have hd (z) : Tendsto (Δ z) atTop (𝓝 0) := by
    simpa only [Δ, neg_sub, neg_zero] using (time_shift e Ω hΩ hb hA ha hc (v z) u hB hu).neg
  have ht := (tendsto_finsetSum (Finset.univ : Finset (𝓞 K ⧸ I))
    (fun z _ => hd z)).div_const (Fintype.card (𝓞 K ⧸ I) : ℝ)
  simp only [Finset.sum_const_zero, zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  have hmean : (𝔼 z, Δ z R) = (∑ z, Δ z R) / (Fintype.card (𝓞 K ⧸ I) : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
  refine hmean.symm.trans ?_
  unfold Δ
  rw [Finset.expect_sub_distrib, Fintype.expect_const]
  change timeAverage e Ω a u R - _ = timeAverage e Ω a u R - _
  apply congrArg (timeAverage e Ω a u R - ·)
  unfold timeAverage
  rw [← Finset.expect_div, Finset.expect_sum_comm]
  simp only [← Finset.mul_expect, he, mul_one]
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

end SarnakK.OrdinaryLaw
