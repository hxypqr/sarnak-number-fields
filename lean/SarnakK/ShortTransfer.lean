module

public import SarnakK.Reduction

/-!
# From maximal test cancellation to short-box uniformity

Tests are indexed by a complexity bound. A separate inverse theorem has
to put a witness in the test class at some fixed complexity, independently
of the centre, and a separate arithmetic estimate has to control the
average of the pointwise supremum at each fixed complexity.

The archimedean counting bound is unconditional. Reducing integral coordinates
modulo an integer larger than twice the archimedean radius is injective
on the sampled annulus, by Kronecker's theorem.
-/

@[expose] public section

namespace SarnakK
open Filter Topology NumberField
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

theorem integral_eq_zero_of_small_conjugates (y : 𝓞 K)
    (h : ∀ φ : K →+* ℂ, ‖φ (y : K)‖ < 1) : y = 0 := by
  by_contra hy
  have hne : (y : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  obtain ⟨k, hk, hpow⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ hne
    (SetLike.coe_mem y) (fun φ => (h φ).le)
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have hlt := pow_lt_one₀ (norm_nonneg _) (h φ) hk.ne'
  rw [← norm_pow, ← map_pow, hpow, map_one, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem annulus_card_le_modulus (e : Coordinates K) (L X : ℝ) (m : ℕ) [NeZero m]
    (hm : 2 * (L * X) < (m : ℝ)) :
    (annulus K L X).card ≤ m ^ Module.finrank ℚ K := by
  let f : ↥(annulus K L X) → Fin (Module.finrank ℚ K) → ZMod m :=
    fun x j => (e x.val j : ZMod m)
  have hf : Function.Injective f := by
    intro u v huv
    have hd (j : Fin (Module.finrank ℚ K)) : (m : ℤ) ∣ e (u.val - v.val) j := by
      apply (CharP.intCast_eq_zero_iff (ZMod m) m _).mp
      rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
      exact congrFun huv j
    choose t ht using hd
    let y := e.symm t
    have hy : u.val - v.val = (m : 𝓞 K) * y := by
      apply e.injective
      rw [← nsmul_eq_mul, map_nsmul]
      funext j
      rw [Pi.smul_apply, nsmul_eq_mul, ht, show e y = t from e.apply_symm_apply t]
    have hz : y = 0 := by
      apply integral_eq_zero_of_small_conjugates
      intro φ
      have hu := ((mem_annulus.mp u.property) φ).2
      have hv := ((mem_annulus.mp v.property) φ).2
      have hlt : ‖φ (u.val : K) - φ (v.val : K)‖ < (m : ℝ) :=
        (norm_sub_le _ _).trans_lt ((add_le_add hu hv).trans_lt (by linarith only [hm]))
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
        ← map_sub, ← map_sub, hy, map_mul, map_natCast, map_mul, map_natCast,
        norm_mul, Complex.norm_natCast] at hlt
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt :
        (m : ℝ) * ‖φ (y : K)‖ < (m : ℝ) * 1) (by positivity)
    apply Subtype.ext
    exact sub_eq_zero.mp (by rw [hy, hz, mul_zero])
  simpa [ZMod.card] using Fintype.card_le_of_injective f hf

theorem annulus_card_bound (e : Coordinates K) (L : ℝ) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ((annulus K L X).card : ℝ) ≤ C * X ^ Module.finrank ℚ K := by
  have hL' : 0 < L := zero_lt_one.trans hL
  refine ⟨(2 * L + 1) ^ Module.finrank ℚ K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hp := zero_lt_one.trans_le hX
  let m : ℕ := ⌊2 * (L * X)⌋₊ + 1
  have hm : 2 * (L * X) < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one (2 * (L * X))
  have hm' : (m : ℝ) ≤ (2 * L + 1) * X := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2 * (L * X)), hX]
  rw [← mul_pow]
  refine le_trans (b := (m : ℝ) ^ Module.finrank ℚ K) ?_
    (pow_le_pow_left₀ (by positivity) hm' _)
  exact_mod_cast annulus_card_le_modulus e L X m hm

theorem boxUniformity_abs_le_one {G : Type} [AddCommGroup G]
    (B : Finset G) (s : ℕ) (f : G → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |boxUniformity B s f| ≤ 1 := by
  unfold boxUniformity
  refine (Real.abs_rpow_le_abs_rpow _ _).trans
    (Real.rpow_le_one (abs_nonneg _) ?_ (by positivity))
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (cubesIn B s).card by positivity)]
  by_cases hz : (cubesIn B s).card = 0
  · simp [hz]
  rw [div_le_one₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ cubesIn B s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← Real.norm_eq_abs, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
      rw [Real.norm_eq_abs]
      exact hf _
    _ = _ := by simp

/-- Complexity classes need not be finite. We retain only one-bounded words. -/
abbrev AdmissibleTests (T : Set (𝓞 K → ℂ)) := {w : 𝓞 K → ℂ // w ∈ T ∧ ∀ i, ‖w i‖ ≤ 1}

noncomputable def testCorrelation (e : Coordinates K) (h : ℕ) (n : 𝓞 K)
    (w : 𝓞 K → ℂ) : ℝ :=
  ‖∑ i ∈ cube e h, (weight .liouville (n + i) : ℂ) * w i‖ / (cube e h).card

theorem testCorrelation_le_one (e : Coordinates K) (h : ℕ) (n : 𝓞 K)
    (w : 𝓞 K → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) : testCorrelation e h n w ≤ 1 := by
  unfold testCorrelation
  by_cases hz : (cube e h).card = 0
  · rw [hz, Nat.cast_zero, div_zero]; exact zero_le_one
  rw [div_le_one₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ cube e h, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans (hw i)
    _ = _ := by simp

noncomputable def maximalTest (e : Coordinates K) (T : Set (𝓞 K → ℂ)) (h : ℕ)
    (n : 𝓞 K) : ℝ :=
  ⨆ w : AdmissibleTests T, testCorrelation e h n w.val

noncomputable def maximalAverage (e : Coordinates K) (T : Set (𝓞 K → ℂ)) (L : ℝ)
    (h : ℕ) (X : ℝ) : ℝ :=
  (∑ n ∈ annulus K L X, maximalTest e T h n) / X ^ Module.finrank ℚ K

/-- Inverse input. Both the test complexity and the gain are chosen
before the length and the centre. Tests may depend on the centre. -/
def DetectsLargeBoxes (e : Coordinates K) (tests : ℕ → Set (𝓞 K → ℂ)) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ h : ℕ in atTop, ∀ n : 𝓞 K,
      η ≤ |boxUniformity (cube e h) s (fun i => weight .liouville (n+i))| →
      ∃ w : AdmissibleTests (tests k), ρ ≤ testCorrelation e h n w.val

/-- Arithmetic input. The supremum is inside the average over centres. -/
def MaximalTestDecay (e : Coordinates K) (tests : ℕ → Set (𝓞 K → ℂ)) : Prop :=
  ∀ k : ℕ, ∀ L : ℝ, 1 < L → ShortBoxDecay (maximalAverage e (tests k) L)

theorem shortBoxInput_of_tests {e : Coordinates K} {tests : ℕ → Set (𝓞 K → ℂ)}
    (hinv : DetectsLargeBoxes e tests) (hmax : MaximalTestDecay e tests) : ShortBoxInput e := by
  intro s hs L hL h X hh hX hslow
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C, hC, hcount⟩ := annulus_card_bound e L hL
  let η := (ε / 2) / C
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨k, ρ, hρ, hin⟩ := hinv s hs η hη
  have hsmall := Metric.tendsto_nhds.mp (hmax k L hL h X hh hX hslow)
    (ε / 2 * ρ) (by positivity)
  filter_upwards [hX.eventually hcount, hX.eventually (eventually_gt_atTop (0 : ℝ)),
    hh.eventually hin, hsmall] with j hj hpos hdet htest
  let B := cube e (h j)
  let U (n : 𝓞 K) := boxUniformity B s (fun i => weight .liouville (n+i))
  let M := maximalTest e (tests k) (h j)
  have hb (n : 𝓞 K) : |U n| ≤ η + M n / ρ := by
    by_cases hu : η ≤ |U n|
    · obtain ⟨w, hw⟩ := hdet n hu
      have hw' : ρ ≤ M n := by
        refine hw.trans (le_ciSup (f := fun w : AdmissibleTests (tests k) =>
          testCorrelation e (h j) n w.val) ?_ w)
        exact ⟨1, by
          rintro _ ⟨v, rfl⟩
          exact testCorrelation_le_one _ _ _ v.val v.property.2⟩
      exact (boxUniformity_abs_le_one B s (fun i => weight .liouville (n+i))
        (fun i => abs_weight_le_one .liouville (n+i))).trans
        (((one_le_div₀ hρ).mpr hw').trans (le_add_of_nonneg_left hη.le))
    · have hm : 0 ≤ M n := by
        unfold M maximalTest
        exact Real.iSup_nonneg fun _ => by unfold testCorrelation; positivity
      exact (not_le.mp hu).le.trans (le_add_of_nonneg_right (div_nonneg hm hρ.le))
  let F := annulus K L (X j)
  let V := X j ^ Module.finrank ℚ K
  have hV : 0 < V := by unfold V; positivity
  rw [Real.dist_eq, sub_zero] at htest ⊢
  have hms : (∑ n ∈ F, M n) < ε / 2 * ρ * V :=
    (div_lt_iff₀ hV).mp (abs_lt.mp htest).2
  change |(∑ n ∈ F, U n) / V| < ε
  rw [abs_div, abs_of_pos hV, div_lt_iff₀ hV]
  calc
    _ ≤ ∑ n ∈ F, |U n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ F, (η + M n / ρ) := Finset.sum_le_sum fun n _ => hb n
    _ = (F.card : ℝ) * η + (∑ n ∈ F, M n) / ρ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    _ < (C * V) * η + ε / 2 * V := by
      refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hj hη.le) ?_
      rw [div_lt_iff₀ hρ, mul_right_comm]
      exact hms
    _ = ε * V := by unfold η; field_simp; ring

end SarnakK
