module

public import SarnakK.Sieve

/-!
# Removing a periodic multiplier by disjoint translates

Choose any number of shifts in the period lattice that give off-diagonal
cancellation for the unweighted word. The diagonal costs only the number
of shifts. Cauchy–Schwarz and the uniform boundary estimate then remove
the original multiplier. The individual shifts need not be injectively
indexed, provided all off-diagonal limits hold.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped Classical NumberField

variable {G : Type} [AddCommGroup G] {A : ℝ → Finset G} {W : ℝ → ℝ}

/-- A variance bound for the sum of m translates. -/
private lemma translate_variance (u : G → ℝ) (hu : ∀ n, |u n| ≤ 1)
    {L : ℝ} (hW : ∀ᶠ R in atTop, 0 < W R)
    (hmass : ∀ᶠ R in atTop, ((A R).card : ℝ) ≤ L * W R)
    {m : ℕ} (hm : 0 < (m : ℝ)) (v : Fin m → G)
    (hoff : ∀ i j : Fin m, i ≠ j → Tendsto
      (fun R : ℝ => (∑ n ∈ A R, u (n + v i) * u (n + v j)) / W R) atTop (𝓝 0)) :
    ∀ᶠ R in atTop, (∑ n ∈ A R, (∑ i, u (n + v i)) ^ 2) ≤ (L + 1) * m * W R := by
  let pair (n : G) (i j : Fin m) := u (n + v i) * u (n + v j)
  let off (n : G) := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, pair n i j
  have ht : Tendsto (fun R => (∑ n ∈ A R, off n) / W R) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun i _ =>
      tendsto_finsetSum (Finset.univ.erase i) (fun j hj =>
        hoff i j (Finset.mem_erase.mp hj).1.symm))
    simp only [Finset.sum_const_zero, ← Finset.sum_div] at h
    refine h.congr' (Eventually.of_forall fun R => ?_)
    dsimp only [off, pair]
    rw [Finset.sum_comm (s := A R)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_comm
  have hs (n : G) : (∑ i, u (n + v i)) ^ 2 ≤ (m : ℝ) + off n := by
    rw [sq, Finset.sum_mul_sum]
    calc
      _ ≤ ∑ i : Fin m, (1 + ∑ j ∈ Finset.univ.erase i, pair n i j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        change (∑ j, pair n i j) ≤ 1 + ∑ j ∈ Finset.univ.erase i, pair n i j
        have he := Finset.sum_erase_eq_sub (f := pair n i) (Finset.mem_univ i)
        rw [he]
        have hsq : pair n i i ≤ 1 := by
          unfold pair
          rw [← sq, ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hu _)
        linarith only [hsq]
      _ = _ := by simp [Finset.sum_add_distrib, off]
  filter_upwards [hW, hmass, ht.eventually (gt_mem_nhds hm)] with R hp hcard hsmall
  have ho : ∑ n ∈ A R, off n ≤ (m : ℝ) * W R := ((div_lt_iff₀ hp).mp hsmall).le
  refine (Finset.sum_le_sum (s := A R) (fun n _ => hs n)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith only [ho, mul_le_mul_of_nonneg_right hcard hm.le]

private lemma periodic_average_real (reg : RegularWindows A W)
    (u : G → ℝ) (hu : ∀ n, |u n| ≤ 1)
    (g : G → ℝ) (hg : ∀ n, |g n| ≤ 1)
    (h : ∀ m : ℕ, ∃ v : Fin m → G, (∀ n i, g (n + v i) = g n) ∧
      ∀ i j : Fin m, i ≠ j → Tendsto
        (fun R : ℝ => (∑ n ∈ A R, u (n + v i) * u (n + v j)) / W R) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R in atTop, |∑ n ∈ A R, g n * u n| ≤ η * W R := by
  obtain ⟨L, hL, hmass⟩ := reg.mass
  let δ := η / 2
  have hd : 0 < δ := half_pos hη
  obtain ⟨m, hm⟩ := exists_nat_gt (L * (L + 1) / δ ^ 2)
  have hp : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hcoef : L * (L + 1) ≤ (m : ℝ) * δ ^ 2 :=
    ((div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hm).le
  obtain ⟨v, hper, hoff⟩ := h m
  let B (n : G) := ∑ i, u (n + v i)
  let a (n : G) := g n * u n
  have ha (n : G) : |a n| ≤ 1 := by
    unfold a
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg n)).trans (hu n)
  have hshift : ∀ᶠ R in atTop, ∀ i ∈ (Finset.univ : Finset (Fin m)),
      |(∑ n ∈ A R, a (n + v i)) - ∑ n ∈ A R, a n| ≤ δ * W R :=
    (eventually_all_finset _).mpr fun i _ => (reg.shift (v i) δ hd).mono fun _ hx => hx a ha
  filter_upwards [reg.pos, hmass, hshift, translate_variance u hu reg.pos hmass hp v hoff]
    with R hW hcard hslide hvar
  let S := ∑ n ∈ A R, a n
  let J := ∑ n ∈ A R, g n * B n
  have heq : J - (m : ℝ) * S =
      ∑ i : Fin m, ((∑ n ∈ A R, a (n + v i)) - S) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_comm]
    simp only [J, B, a, hper, Finset.mul_sum]
  have herr : |J - (m : ℝ) * S| ≤ (m : ℝ) * (δ * W R) := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hslide).trans ?_)
    simp
  have hg2 : (∑ n ∈ A R, g n ^ 2) ≤ L * W R := by
    refine le_trans (b := ∑ _n ∈ A R, (1 : ℝ)) (Finset.sum_le_sum fun n _ => ?_) ?_
    · rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hg n)
    · simpa using hcard
  have hJ : |J| ≤ (m : ℝ) * (δ * W R) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (A R) g B).trans ?_
    refine (mul_le_mul hg2 hvar (by positivity) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (m : ℝ) * W R ^ 2)]
  apply le_of_mul_le_mul_left _ hp
  calc
    (m : ℝ) * |S| = |J - (J - (m : ℝ) * S)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_pos hp]
    _ ≤ |J| + |J - (m : ℝ) * S| := abs_sub _ _
    _ ≤ _ := (add_le_add hJ herr).trans_eq (by unfold δ; ring)

variable {K : Type} [Field K] [NumberField K]

/-- Off-diagonal correlations of arbitrarily many translates inside each
period lattice suffice for cancellation against every periodic multiplier. -/
theorem periodic_average {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}
    (reg : RegularWindows A W) (u : 𝓞 K → ℝ) (hu : ∀ n, |u n| ≤ 1)
    (hcorr : ∀ p : ℕ, 0 < p → ∀ m : ℕ, ∃ t : Fin m → 𝓞 K, ∀ i j : Fin m, i ≠ j →
      Tendsto (fun R : ℝ =>
        (∑ n ∈ A R, u (n + (p : 𝓞 K) * t i) * u (n + (p : 𝓞 K) * t j)) / W R)
        atTop (𝓝 0))
    (c : 𝓞 K → ℂ) (hc : PeriodicWeight c) :
    Tendsto (fun R : ℝ => (∑ n ∈ A R, c n * (u n : ℂ)) / (W R : ℂ)) atTop (𝓝 0) := by
  obtain ⟨M, hM, hbound⟩ := hc.bounded
  obtain ⟨p, hp, hper⟩ := hc
  have hr (φ : ℂ → ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ R in atTop, |∑ n ∈ A R, (φ (c n) / M) * u n| ≤ η * W R := by
    refine periodic_average_real reg u hu (fun n => φ (c n) / M) ?_ ?_ η hη
    · intro n
      change |φ (c n) / M| ≤ 1
      rw [abs_div, abs_of_pos hM, div_le_one hM]
      exact (hφ _).trans (hbound n)
    · intro m
      obtain ⟨t, ht⟩ := hcorr p hp m
      exact ⟨fun i => (p : 𝓞 K) * t i, fun n i => congrArg (fun z => φ z / M) (hper n (t i)), ht⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (4 * M)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [reg.pos, hr Complex.re Complex.abs_re_le_norm η hη,
    hr Complex.im Complex.abs_im_le_norm η hη] with R hW h₁ h₂
  let S := ∑ n ∈ A R, c n * (u n : ℂ)
  have hre : S.re = M * ∑ n ∈ A R, ((c n).re / M) * u n := by
    unfold S
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    field_simp
  have him : S.im = M * ∑ n ∈ A R, ((c n).im / M) * u n := by
    unfold S
    rw [Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    field_simp
  change dist (S / (W R : ℂ)) 0 < ε
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hW, div_lt_iff₀ hW]
  calc
    ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
    _ ≤ M * (η * W R) + M * (η * W R) := by
      rw [hre, him, abs_mul, abs_mul, abs_of_pos hM]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hM.le)
        (mul_le_mul_of_nonneg_left h₂ hM.le)
    _ = ε / 2 * W R := by unfold η; field_simp; ring
    _ < ε * W R := mul_lt_mul_of_pos_right (half_lt_self hε) hW

end SarnakK
