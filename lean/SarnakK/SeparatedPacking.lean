module

public import SarnakK.SeparatedTests
public import SarnakK.AnnulusSlide
public import SarnakK.PrimeTransfer

/-!
# The first harmonic test from separated correlations

Choose the separation constant before taking the limit in the ambient
scale. Every block of side at most the testing side then meets at most one
translated cube. In particular, cutting to aligned blocks only restricts
one phased test to an intersection of two boxes.

The change to harmonic weights is uniform in all the tests. We use the
product formula to compare the weights inside a cube before choosing phases.
The second slot of `PrimeTransfer.harmonic` uses conjugated coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology NumberField Metric PrimeTransfer
open scoped NumberField BigOperators Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

namespace SeparatedPacking

private def N (x : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span {x})

private theorem product_formula (x : 𝓞 K) :
    N x = ∏ v : InfinitePlace K, v (x : K) ^ v.mult := by
  have hn : (Ideal.absNorm (Ideal.span {x}) : ℝ) = (|Algebra.norm ℚ (x : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Int.cast_abs,
      Rat.cast_intCast, ← Int.natCast_natAbs, Int.cast_natCast]
  unfold N
  rw [hn, InfinitePlace.prod_eq_abs_norm]

private theorem compare_norms {x y : 𝓞 K} {t : ℝ}
    (h : ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ t * ‖φ (y : K)‖) :
    N x ≤ t ^ Module.finrank ℚ K * N y := by
  rw [product_formula, product_formula]
  calc
    _ ≤ ∏ v : InfinitePlace K, (t * v (y : K)) ^ v.mult := by
      refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg v _) _) ?_
      intro v _
      apply pow_le_pow_left₀ (apply_nonneg v _)
      rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
      exact h _
    _ = _ := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]

private theorem annulus_norm {L X : ℝ} (hL : 0 < L) (hX : 0 < X)
    {x : 𝓞 K} (hx : x ∈ annulus K L X) :
    0 < N x ∧ N x ≤ (L * X) ^ Module.finrank ℚ K := by
  rw [product_formula]
  constructor
  · refine Finset.prod_pos fun v _ => pow_pos ?_ _
    rw [← InfinitePlace.norm_embedding_eq]
    exact (div_pos hX hL).trans_le ((mem_annulus.mp hx) _).1
  calc
    _ ≤ ∏ v : InfinitePlace K, (L * X) ^ v.mult := by
      refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg v _) _) ?_
      intro v _
      apply pow_le_pow_left₀ (apply_nonneg v _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact ((mem_annulus.mp hx) _).2
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

private theorem relative_error {L X q ε : ℝ} (hL : 0 < L) (hX : 0 < X)
    (hq : 0 ≤ q) (he : 0 ≤ ε) (hsmall : (1 + q) ^ Module.finrank ℚ K ≤ 1 + ε)
    {x i : 𝓞 K} (hx : x ∈ annulus K L X) (hy : x + i ∈ annulus K (2 * L) X)
    (hi : ∀ φ : K →+* ℂ, ‖φ (i : K)‖ ≤ q * (X / (2 * L))) :
    |N x / N (x+i) - 1| ≤ ε := by
  have hn := (annulus_norm hL hX hx).1
  have hm := (annulus_norm (L := 2 * L) (by positivity) hX hy).1
  have hg (φ : K →+* ℂ) : φ ((x+i : 𝓞 K) : K) = φ (x : K) + φ (i : K) := by
    simp only [RingOfIntegers.coe_eq_algebraMap, map_add]
  have hb : N x ≤ (1 + ε) * N (x+i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall hm.le)
    refine compare_norms fun φ => ?_
    have ha := (hi φ).trans (mul_le_mul_of_nonneg_left ((mem_annulus.mp hy) φ).1 hq)
    have hd := norm_sub_le (φ ((x+i : 𝓞 K) : K)) (φ (i : K))
    rw [show φ ((x+i : 𝓞 K) : K) - φ (i : K) = φ (x : K) by
      rw [hg, add_sub_cancel_right]] at hd
    linarith only [hd, ha]
  have hc : N (x+i) ≤ (1 + ε) * N x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall hn.le)
    refine compare_norms fun φ => ?_
    have ha : X / (2 * L) ≤ ‖φ (x : K)‖ :=
      (div_le_div_of_nonneg_left hX.le hL (by linarith)).trans ((mem_annulus.mp hx) φ).1
    rw [hg]
    refine (norm_add_le _ _).trans ?_
    linarith only [(hi φ).trans (mul_le_mul_of_nonneg_left ha hq)]
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hm, div_le_iff₀ hm]
  constructor
  · rcases le_total (N (x+i)) (N x) with h|h
    · linarith only [h, mul_nonneg he hm.le]
    · linarith only [hc, mul_le_mul_of_nonneg_left h he]
  · linarith only [hb]

private theorem cube_bound (e : Coordinates K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℕ in atTop, ∀ i ∈ cube e h, ∀ φ : K →+* ℂ,
      ‖φ (i : K)‖ ≤ B * (h : ℝ) := by
  let Ω := closedBall (0 : Fin (Module.finrank ℚ K) → ℝ) 1
  have hΩ : Bornology.IsBounded Ω := isBounded_closedBall
  obtain ⟨B, hB, hb⟩ := region_embeddings e Ω hΩ
  refine ⟨B, hB, ?_⟩
  have hc : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually hb, hc.eventually (eventually_gt_atTop 0)] with h hh hp
  intro i hi φ
  refine hh i ?_ φ
  apply (mem_region e Ω hΩ hp i).mpr
  unfold Ω
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  have hj := (mem_cube_coords e _ _).mp hi j
  have ha : |e i j| ≤ (h : ℤ) := by rw [abs_of_nonneg hj.1]; exact hj.2.le
  exact_mod_cast ha

private theorem align (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp, div_self hp.ne']
  · rw [div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
    exact_mod_cast hp.ne'

private theorem freeze {B : Finset (𝓞 K)} (x : 𝓞 K) (w : 𝓞 K → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) {ε : ℝ}
    (herr : ∀ i ∈ B, |N x / N (x+i) - 1| ≤ ε) :
    ‖∑ i ∈ B, (weight .liouville (x+i) : ℂ) * w i‖ ≤
      N x * ‖∑ i ∈ B, (weight .liouville (x+i) : ℂ) * w i / normN (x+i)‖ +
        B.card * ε := by
  let u (i : 𝓞 K) := (weight .liouville (x+i) : ℂ) * w i
  let a := (N x : ℂ) * ∑ i ∈ B, u i / normN (x+i)
  have ha : ‖a - ∑ i ∈ B, u i‖ ≤ B.card * ε := by
    unfold a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ B, ε := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hu : ‖u i‖ ≤ 1 := by
          unfold u
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans (hw i)
        have hr : (N x : ℂ) * (u i / normN (x+i)) - u i =
            u i * ((N x / N (x+i) - 1 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
            show (N (x+i) : ℂ) = normN (x+i) by unfold N normN; rw [Complex.ofReal_natCast]]
          ring
        rw [hr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (herr i hi)
      _ = _ := by simp
  have h := norm_sub_le a (a - ∑ i ∈ B, u i)
  rw [sub_sub_cancel] at h
  have hm : 0 ≤ N x := by unfold N; positivity
  have h' := h.trans (add_le_add le_rfl ha)
  unfold a at h'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm] at h'
  exact h'

private theorem centres_unique (e : Coordinates K) {h C : ℕ} (hh : 0 < h)
    {B : ℝ} (hC : 4 * B < C)
    (hb : ∀ i ∈ cube e h, ∀ φ : K →+* ℂ, ‖φ (i : K)‖ ≤ B * (h : ℝ))
    {A : Finset (𝓞 K)} (hs : SeparatedCentres A (C * h))
    {x y : ↥A} {z i i' t t' : 𝓞 K}
    (hi : i ∈ cube e h) (hi' : i' ∈ cube e h)
    (ht : t ∈ cube e h) (ht' : t' ∈ cube e h)
    (hx : x.val + i = z + t) (hy : y.val + i' = z + t') : x = y := by
  by_contra hne
  obtain ⟨φ,hφ⟩ := hs x.val x.property y.val y.property (fun h => hne (Subtype.ext h))
  have he : x.val - y.val = (t-i) - (t'-i') := by
    linear_combination hx - hy
  let f := φ.comp (algebraMap (𝓞 K) K)
  have hf : f x.val - f y.val = (f t - f i) - (f t' - f i') := by
    rw [← map_sub, he, map_sub, map_sub, map_sub]
  change ((C * h : ℕ) : ℝ) ≤ ‖f x.val - f y.val‖ at hφ
  rw [Nat.cast_mul, hf] at hφ
  have hu := (hφ.trans (norm_sub_le _ _)).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (hb t ht φ) (hb i hi φ)))
      ((norm_sub_le _ _).trans (add_le_add (hb t' ht' φ) (hb i' hi' φ))))
  linarith only [hu, mul_lt_mul_of_pos_right hC (by positivity : 0 < (h : ℝ))]

private theorem assemble (e : Coordinates K) {h C : ℕ} (hh : 0 < h)
    {B : ℝ} (hC : 4 * B < C)
    (hb : ∀ i ∈ cube e h, ∀ φ : K →+* ℂ, ‖φ (i : K)‖ ≤ B * (h : ℝ))
    {A S : Finset (𝓞 K)} (hs : SeparatedCentres A (C * h))
    (hS : ∀ x : ↥A, ∀ i ∈ cube e h, x.val + i ∈ S)
    (f : ↥A → 𝓞 K → ℂ) (hf : ∀ y i, ‖f y i‖ ≤ 1) :
    ∃ F : 𝓞 K → ℂ, (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ S, F n = 0) ∧
      (∀ y : ↥A, ∀ i ∈ cube e h, F (y.val+i) = f y i) ∧
      (∀ z : 𝓞 K, (∀ t ∈ cube e h, F (z+t) = 0) ∨
        ∃ y : ↥A, ∀ t ∈ cube e h, F (z+t) =
          if z+t-y.val ∈ cube e h then f y (z+t-y.val) else 0) ∧
      (∀ g : 𝓞 K → ℂ, ∑ n ∈ S, g n * F n =
        ∑ y : ↥A, ∑ i ∈ cube e h, g (y.val+i) * f y i) := by
  let D := ↥A × ↥(cube e h)
  let a (u : D) := u.1.val + u.2.val
  have ha : Function.Injective a := by
    intro u v he
    have hy : u.1 = v.1 := centres_unique e hh hC hb hs (z := u.1.val)
      u.2.property v.2.property u.2.property u.2.property rfl he.symm
    change u.1.val + u.2.val = v.1.val + v.2.val at he
    rw [hy] at he
    exact Prod.ext hy (Subtype.ext (add_left_cancel he))
  let T := Finset.univ.image a
  have hsub : T ⊆ S := by
    intro n hn
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hn
    exact hS u.1 u.2.val u.2.property
  let F (n : 𝓞 K) := if h : ∃ u : D, a u = n then
    f (Classical.choose h).1 (Classical.choose h).2.val else 0
  have hval (u : D) : F (a u) = f u.1 u.2.val := by
    have hv : ∃ v : D, a v = a u := ⟨u,rfl⟩
    unfold F
    rw [dite_eq_left hv, ha (Classical.choose_spec hv)]
  have hzero (n : 𝓞 K) (hn : n ∉ T) : F n = 0 := by
    have hv : ¬∃ u : D, a u = n := by
      rintro ⟨u, rfl⟩
      exact hn (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
    unfold F
    rw [dite_eq_right hv]
  have hblock (y : ↥A) (i : 𝓞 K) (hi : i ∈ cube e h) : F (y.val+i) = f y i :=
    hval (y, ⟨i,hi⟩)
  refine ⟨F, ?_, fun n hn => hzero n (fun h => hn (hsub h)), hblock, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ T
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hn
      rw [hval]
      exact hf _ _
    · rw [hzero n hn, norm_zero]
      exact zero_le_one
  · intro z
    by_cases hit : ∃ t ∈ cube e h, z+t ∈ T
    · obtain ⟨t,ht,hm⟩ := hit
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hm
      refine Or.inr ⟨u.1, fun s hs' => ?_⟩
      split_ifs with hi
      · have he := hblock u.1 _ hi
        rw [show u.1.val + (z+s-u.1.val) = z+s by abel] at he
        exact he
      apply hzero
      intro hv
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hv
      have he : u.1 = v.1 := centres_unique e hh hC hb hs
        u.2.property v.2.property ht hs' hu hv
      change v.1.val + v.2.val = z+s at hv
      apply hi
      rw [he, ← hv, show v.1.val + v.2.val - v.1.val = v.2.val by abel]
      exact v.2.property
    · exact Or.inl fun t ht => hzero _ (fun hm => hit ⟨t,ht,hm⟩)
  · intro g
    rw [← Finset.sum_subset (f := fun n => g n * F n) hsub
      (fun n _ hn => by rw [hzero n hn, mul_zero])]
    unfold T
    rw [Finset.sum_image ha.injOn]
    simp only [hval]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_coe_sort (cube e h) (fun i => g (x.val+i) * f x i)

end SeparatedPacking

open SeparatedPacking

/-- A single bounded test carries all the local correlations into the harmonic
pairing. Its restriction to any box of side at most `H j` is zero or the
restriction of a single phased input test, cut to a translated cube. -/
theorem separated_harmonic_packing (e : Coordinates K) {L : ℝ} (hL : 1 < L)
    {H : ℕ → ℕ} {X : ℕ → ℝ} (hh : Tendsto H atTop atTop)
    (hx : Tendsto X atTop atTop) (hp : Subpower H X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ j in atTop,
      ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) → SeparatedCentres A (C * H j) →
      ∀ T : Set (𝓞 K → ℂ), ∀ w : ↥A → AdmissibleTests T,
      (∀ y : ↥A, ρ ≤ testCorrelation e (H j) y.val (w y).val) →
      ∃ (c : ↥A → ℂ) (F : 𝓞 K → ℂ), (∀ y, ‖c y‖ = 1) ∧ (∀ n, ‖F n‖ ≤ 1) ∧
        (∀ n ∉ annulus K (2 * L) (X j), F n = 0) ∧
        (∀ y : ↥A, ∀ i ∈ cube e (H j), F (y.val+i) = c y * (w y).val i) ∧
        (∀ r ≤ H j, ∀ z : 𝓞 K, (∀ t ∈ cube e r, F (z+t) = 0) ∨
          ∃ y : ↥A, ∀ t ∈ cube e r, F (z+t) =
            if z+t-y.val ∈ cube e (H j) then c y * (w y).val (z+t-y.val) else 0) ∧
        ρ / 2 * ((H j : ℝ) ^ Module.finrank ℚ K * A.card) ≤
          (L * X j) ^ Module.finrank ℚ K *
          (harmonic (annulus K (2 * L) (X j))
            (fun n => (weight .liouville n : ℂ)) F).re := by
  have hL' : 0 < L := zero_lt_one.trans hL
  obtain ⟨B,hB,hb⟩ := cube_bound e
  obtain ⟨C,hC⟩ := exists_nat_gt (4 * B)
  refine ⟨C, Nat.cast_pos.mp (lt_trans (by positivity) hC), ?_⟩
  let q (j : ℕ) := (2 * L * B) * ((H j : ℝ) / X j)
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [q, mul_zero] using (hp.tendsto_ratio hh hx).const_mul (2 * L * B)
  have hsmall : Tendsto (fun j => (1 + q j) ^ Module.finrank ℚ K) atTop (𝓝 1) := by
    have ho : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using (ho.add hq).pow (Module.finrank ℚ K)
  filter_upwards [hh.eventually hb, hh.eventually (eventually_gt_atTop 0),
    hx.eventually (eventually_gt_atTop 0), annulus_slide e hL hh hx hp,
    hsmall.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ρ / 2))]
      with j hbj hj hX hslide he
  intro A hA hs T w hw
  let U := cube e (H j)
  let Z (y : ↥A) := ∑ i ∈ U,
    (weight .liouville (y.val+i) : ℂ) * (w y).val i / normN (y.val+i)
  have hZ (y : ↥A) : ρ / 2 * U.card ≤ (L * X j) ^ Module.finrank ℚ K * ‖Z y‖ := by
    have hy := hA y.property
    have he' : (1 + q j) ^ Module.finrank ℚ K ≤ 1 + ρ / 2 := le_of_lt he
    have herr (i : 𝓞 K) (hi : i ∈ U) : |N y.val / N (y.val+i) - 1| ≤ ρ / 2 := by
      refine relative_error hL' hX (by unfold q; positivity) (by positivity) he' hy
        (hslide _ hy _ hi) fun φ => (hbj i hi φ).trans ?_
      apply le_of_eq
      unfold q
      field_simp <;> ring
    have hf := freeze y.val (w y).val (w y).property.2 herr
    have hc : (0 : ℝ) < U.card := by
      unfold U
      rw [card_cube]
      positivity
    have hu := hw y
    unfold testCorrelation at hu
    replace hu := (le_div_iff₀ hc).mp hu
    have hnu := (annulus_norm hL' hX hy).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hnu (norm_nonneg (Z y)))
    unfold Z
    linarith only [hf, hu]
  have hz (y : ↥A) := align (Z y)
  choose c hc heq using hz
  let f (y : ↥A) (i : 𝓞 K) := c y * (w y).val i
  have hf (y : ↥A) (i : 𝓞 K) : ‖f y i‖ ≤ 1 := by
    unfold f
    rw [norm_mul, hc, one_mul]
    exact (w y).property.2 i
  obtain ⟨F,hF,hout,hval,hlocal,hsum⟩ := assemble e hj hC hbj hs
    (S := annulus K (2 * L) (X j)) (fun y => hslide _ (hA y.property)) f hf
  refine ⟨c, F, hc, hF, hout, hval, ?_, ?_⟩
  · intro r hr z
    have hsub : cube e r ⊆ U := by
      intro t ht
      apply (mem_cube_coords e _ _).mpr
      intro u
      have hu := (mem_cube_coords e _ _).mp ht u
      exact ⟨hu.1,hu.2.trans_le (by exact_mod_cast hr)⟩
    rcases hlocal z with hz|⟨y,hy⟩
    · exact Or.inl (fun t ht => hz t (hsub ht))
    · exact Or.inr ⟨y, fun t ht => hy t (hsub ht)⟩
  let g (n : 𝓞 K) := (weight .liouville n : ℂ) / normN n
  have pair : harmonic (annulus K (2 * L) (X j))
      (fun n => (weight .liouville n : ℂ)) F = ∑ y : ↥A, (‖Z y‖ : ℂ) := by
    calc
      _ = ∑ n ∈ annulus K (2 * L) (X j), g n * F n := by
        unfold PrimeTransfer.harmonic
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold g
        rw [div_mul_eq_mul_div]
      _ = _ := by
        rw [hsum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← heq y]
        unfold Z U
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold g f
        ring
  rw [pair, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun y _ => hZ y))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    U, card_cube, Nat.cast_pow]
  exact le_of_eq (by ring)

end SarnakK
