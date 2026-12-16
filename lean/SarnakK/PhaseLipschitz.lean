module

public import SarnakK.NormOne

/-!
# A linear bound for the phase of a continuous character

If the first n powers are close to one, each term of the geometric
sum has real part at least 1/2. The sum then bounds the phase
at the original point by 1/n. The power estimate below uses only
submultiplicativity, so it applies to the mixed archimedean algebra.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem phase_pow_bound {A : Type} [NormedCommRing A] (a : A) (n : ℕ)
    (h : 2 * (n : ℝ) * ‖a - 1‖ < 1) :
    ‖a ^ n - 1‖ ≤ 2 * (n : ℝ) * ‖a - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have hp : 2 * (n : ℝ) * ‖a - 1‖ < 1 := by
      linarith only [h, norm_nonneg (a - 1)]
    have hn := ih hp
    let u := a ^ n - 1
    let v := a - 1
    have huv : ‖u * v‖ ≤ ‖v‖ :=
      (norm_mul_le u v).trans (mul_le_of_le_one_left (norm_nonneg v) (hn.trans hp.le))
    have he : a ^ (n + 1) - 1 = u * v + v + u := by
      unfold u v
      rw [pow_succ]
      ring
    rw [he]
    change ‖u‖ ≤ 2 * (n : ℝ) * ‖v‖ at hn
    change ‖u * v + v + u‖ ≤ 2 * ((n : ℝ) + 1) * ‖v‖
    linarith only [hn, huv, norm_add_le (u * v) v, norm_add_le (u * v + v) u]

private theorem phase_geom_bound (z : ℂ) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ n → ‖z ^ j - 1‖ ≤ 1 / 2) :
    (n : ℝ) * ‖z - 1‖ ≤ 1 := by
  have hs : (n : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range n, z ^ j‖ := by
    calc
      (n : ℝ) / 2 = ∑ _j ∈ Finset.range n, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ (∑ j ∈ Finset.range n, z ^ j).re := by
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hr := (abs_le.mp (Complex.abs_re_le_norm (z ^ j - 1))).1
        rw [Complex.sub_re, Complex.one_re] at hr
        linarith only [hr, h j (Finset.mem_range.mp hj).le]
      _ ≤ _ := Complex.re_le_norm _
  have hm := mul_le_mul_of_nonneg_right hs (norm_nonneg (z - 1))
  rw [← norm_mul, geom_sum_mul] at hm
  linarith only [hm, h n le_rfl]

private theorem phase_index {r d x : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (hx : x ≤ 2) (h : 6 / r * d < x) :
    ∃ n : ℕ, 1 < (n : ℝ) * x ∧ 2 * (n : ℝ) * d < r := by
  have hx' : 0 < x := (mul_nonneg (by positivity : 0 ≤ 6 / r) hd).trans_lt h
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at h
  let n := ⌊1 / x⌋₊ + 1
  have he : (n : ℝ) = (⌊1 / x⌋₊ : ℝ) + 1 := by simp [n]
  refine ⟨n, (div_lt_iff₀ hx').mp ?_, ?_⟩
  · rw [he]
    exact Nat.lt_floor_add_one _
  have hf := (le_div_iff₀ hx').mp (Nat.floor_le (by positivity : 0 ≤ 1 / x))
  have hm : 2 * ((n : ℝ) * x) ≤ 6 := by
    rw [he]
    linarith only [hf, hx]
  apply (mul_lt_mul_iff_of_pos_right hx').mp
  calc
    2 * (n : ℝ) * d * x = 2 * ((n : ℝ) * x) * d := by ring
    _ ≤ 6 * d := mul_le_mul_of_nonneg_right hm hd
    _ < x * r := h
    _ = r * x := mul_comm _ _

variable {K : Type} [Field K] [NumberField K]

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

theorem phase_uniform (τ : P → ↥(normOne K) →ₜ* Circle)
    (ht : Continuous (fun z : P × ↥(normOne K) => τ z.1 z.2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : P, ∀ a : ↥(normOne K),
      ‖(τ p a : ℂ) - 1‖ ≤ C * ‖a.val.val - 1‖ := by
  let F (u : ↥(normOne K)) : C(P, ℂ) :=
    ⟨fun p => (τ p u : ℂ),continuous_subtype_val.comp (ht.comp
      ((continuous_id : Continuous (fun p : P => p)).prodMk continuous_const))⟩
  have hc : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (continuous_subtype_val.comp (ht.comp continuous_swap))
  let V := {a : ↥(normOne K) | ‖F a - 1‖ < 1 / 2}
  have ho : IsOpen V := isOpen_lt (hc.sub continuous_const).norm continuous_const
  obtain ⟨U, hU, he⟩ := (normOne_closedEmbedding K).isEmbedding.isInducing.isOpen_iff.mp ho
  have h1 : (1 : mixedEmbedding.mixedSpace K) ∈ U := by
    change (1 : ↥(normOne K)) ∈ (fun a : ↥(normOne K) => a.val.val) ⁻¹' U
    rw [he]
    change ‖F 1 - 1‖ < 1 / 2
    have hF : F 1 = 1 := by
      apply ContinuousMap.ext
      intro p
      change (τ p 1 : ℂ) = 1
      rw [map_one,Circle.coe_one]
    rw [hF,sub_self,norm_zero]
    norm_num
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU 1 h1
  let r := min ε 1
  have hr : 0 < r := lt_min hε zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  refine ⟨6 / r,(le_div_iff₀ hr).mpr (by linarith),fun p a => ?_⟩
  have hs (u : ↥(normOne K)) (hu : ‖u.val.val - 1‖ < r) : ‖(τ p u : ℂ) - 1‖ ≤ 1 / 2 := by
    have hm : u ∈ V := by
      rw [← he]
      change u.val.val ∈ U
      apply hsub
      rw [Metric.mem_ball,dist_eq_norm]
      exact hu.trans_le (min_le_left _ _)
    change ‖F u - 1‖ < 1 / 2 at hm
    exact ((F u - 1).norm_coe_le_norm p).trans hm.le
  by_contra! h
  have hx : ‖(τ p a : ℂ) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe, norm_one]
    norm_num
  obtain ⟨n, hn, hn'⟩ := phase_index hr (norm_nonneg (a.val.val - 1)) hx h
  refine hn.not_ge (phase_geom_bound (τ p a : ℂ) n ?_)
  intro j hj
  have hj' : 2 * (j : ℝ) * ‖a.val.val - 1‖ < r := by
    refine lt_of_le_of_lt ?_ hn'
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by norm_num)) (norm_nonneg _)
  have hb : ‖(a ^ j).val.val - 1‖ < r :=
    (phase_pow_bound a.val.val j (hj'.trans_le hr')).trans_lt hj'
  simpa only [map_pow, Circle.coe_pow] using hs (a ^ j) hb

theorem phase_lipschitz (τ : ↥(normOne K) →ₜ* Circle) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ↥(normOne K), ‖(τ a : ℂ) - 1‖ ≤ C * ‖a.val.val - 1‖ := by
  obtain ⟨C,hC,h⟩ := phase_uniform (fun _ : Unit => τ) (τ.continuous.comp continuous_snd)
  exact ⟨C,hC,h ()⟩

end SarnakK.Hecke
