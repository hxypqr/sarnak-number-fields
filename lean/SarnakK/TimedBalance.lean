module

public import SarnakK.TimeMultiplication
public import SarnakK.ResidueRays

/-!
# A common outer window for balanced multipliers

The lattice basis extends any additive observable on integers to a real
linear map on mixed space. Apply this to the multiplication operators.
Near one, the normalized operators are within half the identity in
operator norm, giving a uniform comparison even as the scale varies.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField SarnakK.Frequency MeasureTheory Metric Filter Topology
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

private theorem extend_arch_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : 𝓞 K →+ E) :
    ∃ A : M →L[ℝ] E, ∀ n : 𝓞 K, A (arch K n) = u n := by
  let w := (arch K).toAddMonoidHom
  let b := RingOfIntegers.basis K
  let A := (mixedEmbedding.latticeBasis K).constr ℝ (fun i => u (b i))
  have hw (i) : w (b i) = mixedEmbedding.latticeBasis K i := by
    change mixedEmbedding K (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)) = _
    rw [mixedEmbedding.latticeBasis_apply, integralBasis_apply]
  refine ⟨A.toContinuousLinearMap, fun n => ?_⟩
  change A (w n) = u n
  rw [← b.sum_repr n]
  simp only [map_sum, map_zsmul, hw, A, Module.Basis.constr_basis]

theorem arch_time_coordinates (e : Coordinates K) :
    ∃ F : M →L[ℝ] V, ∀ n : 𝓞 K, F (arch K n) = rawTime e n :=
  extend_arch_add (rawTime e)

theorem timeMul_extension (e : Coordinates K) :
    ∃ A : M →L[ℝ] (V →L[ℝ] V), ∀ p : 𝓞 K, A (arch K p) = timeMul e p := by
  let φ : 𝓞 K →+ (J → V) :=
    { toFun := fun a j => rawTime e (a * timeBasis e j)
      map_zero' := by funext j; simp
      map_add' := by intro a b; funext j; simp [add_mul] }
  let B : (J → V) ≃ₗ[ℝ] (V →ₗ[ℝ] V) := (Pi.basisFun ℝ J).constr ℝ
  let T : (J → V) ≃ₗ[ℝ] (V →L[ℝ] V) := B.trans LinearMap.toContinuousLinearMap
  let u : 𝓞 K →+ (V →L[ℝ] V) :=
    { toFun := fun a => T (φ a)
      map_zero' := by simp
      map_add' := by intros; simp }
  exact extend_arch_add u

private theorem close_operators {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P Q I : E →L[ℝ] E} (hI : ∀ x, I x = x)
    (hp : dist P I < 1/2) (hq : dist Q I < 1/2) (x : E) :
    ‖Q x‖ ≤ 3 * ‖P x‖ := by
  rw [dist_eq_norm] at hp hq
  have h (T : E →L[ℝ] E) (ht : ‖T - I‖ < 1/2) : ‖T x - x‖ ≤ 1/2 * ‖x‖ := by
    have hdiff : ‖T x - I x‖ ≤ 1/2 * ‖x‖ :=
      ((T - I).le_opNorm x).trans (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _))
    rwa [hI] at hdiff
  have hl := norm_sub_norm_le x (P x)
  rw [norm_sub_rev] at hl
  have hu := norm_sub_norm_le (Q x) x
  linarith only [hl, hu, h P hp, h Q hq]

theorem timeMul_balance (e : Coordinates K) :
    ∃ U ∈ 𝓝 (1 : M), ∀ n : ℕ, 0 < n → ∀ p q : 𝓞 K,
      (n : ℝ)⁻¹ • arch K p ∈ U → (n : ℝ)⁻¹ • arch K q ∈ U →
      ∀ x : V, ‖timeMul e q x‖ ≤ 3 * ‖timeMul e p x‖ := by
  obtain ⟨A,hA⟩ := timeMul_extension e
  let U := A ⁻¹' ball (A 1) (1/2)
  have hU : U ∈ 𝓝 (1 : M) := by
    apply A.continuous.continuousAt.preimage_mem_nhds
    exact ball_mem_nhds _ (by norm_num)
  have hI (x : V) : A 1 x = x := by
    rw [← map_one (arch K), hA]
    simpa only [Nat.cast_one, one_smul] using timeMul_natCast e 1 x
  refine ⟨U,hU,?_⟩
  intro n hn p q hp hq x
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht (a : 𝓞 K) :
      A ((n : ℝ)⁻¹ • arch K a) ((n : ℝ) • x) = timeMul e a x := by
    rw [map_smul A, hA]
    change (n : ℝ)⁻¹ • timeMul e a ((n : ℝ) • x) = _
    rw [map_smul, inv_smul_smul₀ hn']
  have hh := close_operators (P := A ((n : ℝ)⁻¹ • arch K p))
    (Q := A ((n : ℝ)⁻¹ • arch K q)) (I := A 1) hI hp hq ((n : ℝ) • x)
  simpa only [ht] using hh

private lemma null_balance_frontier {D : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (frontier (closedBall (0 : Fin D → ℝ) r)) = 0 := by
  let z := (0 : Fin D → ℝ)
  have hs : frontier (closedBall z r) ⊆ closedBall z r \ ball z r := by
    rw [frontier, isClosed_closedBall.closure_eq]
    exact fun _ hx => ⟨hx.1, fun hb => hx.2 (interior_maximal ball_subset_closedBall isOpen_ball hb)⟩
  have hfin : volume (ball z r) ≠ ⊤ := by
    rw [Real.volume_pi_ball _ hr]
    exact ENNReal.ofReal_ne_top
  refine measure_mono_null hs ?_
  rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet hfin,
    Real.volume_pi_closedBall _ hr.le, Real.volume_pi_ball _ hr, tsub_self]

theorem timed_balance (e : Coordinates K) :
    ∃ U ∈ 𝓝 (1 : M), ∀ Ω : Set V, Bornology.IsBounded Ω →
      ∃ Ψ : Set V, Bornology.IsBounded Ψ ∧ volume (frontier Ψ) = 0 ∧
      ∀ n : ℕ, 0 < n → ∀ p q : 𝓞 K,
        (n : ℝ)⁻¹ • arch K p ∈ U → (n : ℝ)⁻¹ • arch K q ∈ U →
        (timeMul e p) ⁻¹' Ω ⊆ (timeMul e q) ⁻¹' Ψ := by
  obtain ⟨U,hU,h⟩ := timeMul_balance e
  refine ⟨U,hU,fun Ω hΩ => ?_⟩
  obtain ⟨B,hB,hb⟩ := hΩ.exists_pos_norm_le
  refine ⟨closedBall (0 : V) (3 * B), isBounded_closedBall,
    null_balance_frontier (by positivity), ?_⟩
  intro n hn p q hp hq x hx
  change timeMul e p x ∈ Ω at hx
  change timeMul e q x ∈ closedBall (0 : V) (3 * B)
  rw [mem_closedBall, dist_zero_right]
  exact (h n hn p q hp hq x).trans (mul_le_mul_of_nonneg_left (hb _ hx) (by norm_num))

end SarnakK.OrdinaryLaw
