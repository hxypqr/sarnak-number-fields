module

public import SarnakK.Field

/-!
# Uniform packing of nonzero values of an affine form in an ideal

The norm of any nonzero element of the ideal dominates the ideal norm.
We apply this both to a hit and to differences of two hits. Thus when
there is a hit, the separation scale already fits inside the enclosing
ball. No coprimality between the ideal and the slope is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK

open Filter MeasureTheory Metric NumberField
open scoped NumberField Classical ENNReal

variable {K : Type} [Field K] [NumberField K]

private def vec (e : Coordinates K) : 𝓞 K →+ (Fin (Module.finrank ℚ K) → ℝ) where
  toFun x j := (e x j : ℝ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- In a fixed integral basis, an additive map costs at most a constant
times the maximum absolute coordinate. -/
private lemma linear_cost (e : Coordinates K) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : 𝓞 K →+ E) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : 𝓞 K, ‖f x‖ ≤ B * ‖vec e x‖ := by
  let u (j : Fin (Module.finrank ℚ K)) := e.symm (Pi.single j 1)
  let B := ∑ j, ‖f (u j)‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B + 1, by linarith, fun x => ?_⟩
  have hx : x = ∑ j, (e x j) • u j := by
    apply e.injective
    funext i
    simp only [map_sum, map_zsmul, Finset.sum_apply, u, AddEquiv.apply_symm_apply,
      Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    simp
  calc
    ‖f x‖ = ‖∑ j, (e x j) • f (u j)‖ := by
      conv_lhs => rw [hx, map_sum]
      simp only [map_zsmul]
    _ ≤ ∑ j, ‖(e x j) • f (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖f (u j)‖ * ‖vec e x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_zsmul ℝ, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (vec e x) j) (norm_nonneg _)
    _ = B * ‖vec e x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma region_vec_bound (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) {M R : ℝ} (hmb : ∀ x ∈ Ω, ‖x‖ ≤ M)
    (hp : 0 < R) {n : 𝓞 K} (hn : n ∈ region e Ω R) : ‖vec e n‖ ≤ M * R := by
  have hm : ‖R⁻¹ • vec e n‖ ≤ M := by
    apply hmb
    convert (mem_region e Ω hΩ hp n).mp hn using 1
    funext j
    simp [vec, div_eq_mul_inv, mul_comm]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_comm,
    ← div_eq_mul_inv] at hm
  exact (div_le_iff₀ hp).mp hm

theorem region_embeddings (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop, ∀ x ∈ region e Ω R,
      ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ B * R := by
  obtain ⟨M, hM, hmb⟩ := hΩ.exists_pos_norm_le
  let f := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  obtain ⟨L, hL, hf⟩ := linear_cost e f
  refine ⟨L * M, mul_pos hL hM, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  intro n hn φ
  rw [mul_assoc]
  exact (norm_le_pi_norm (f n) φ).trans ((hf n).trans
    (mul_le_mul_of_nonneg_left (region_vec_bound e Ω hΩ hmb hR hn) hL.le))

private lemma ideal_lower (e : Coordinates K) :
    ∃ L : ℝ, 0 < L ∧ ∀ I : Ideal (𝓞 K), ∀ x : 𝓞 K, x ∈ I → x ≠ 0 →
      (Ideal.absNorm I : ℝ) ≤ (L * ‖vec e x‖) ^ Module.finrank ℚ K := by
  let f := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  obtain ⟨L,hL,hf⟩ := linear_cost e f
  refine ⟨L,hL,fun I x hx hne => ?_⟩
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  rw [Ideal.absNorm_span_singleton] at hd
  have hp : 0 < (Algebra.norm ℤ x).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hne))
  have h₁ : (Ideal.absNorm I : ℝ) ≤ (|Algebra.norm ℚ (x : K)| : ℚ) := by
    rw [← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast]
    have hh := Nat.le_of_dvd hp hd
    have h' : (Ideal.absNorm I : ℤ) ≤ |Algebra.norm ℤ x| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    exact_mod_cast h'
  rw [← InfinitePlace.prod_eq_abs_norm] at h₁
  have h₂ (w : InfinitePlace K) : w (x : K) ≤ L * ‖vec e x‖ := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (norm_le_pi_norm (f x) w.embedding).trans (hf x)
  refine h₁.trans ?_
  calc
    _ ≤ ∏ w : InfinitePlace K, (L * ‖vec e x‖) ^ w.mult := by
      refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) ?_
      exact fun w _ => pow_le_pow_left₀ (apply_nonneg w _) (h₂ w) _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

private lemma pack_separated {D : ℕ} {α : Type} (S : Finset α) (v : α → Fin D → ℝ)
    {r Y : ℝ} (hr : 0 < r) (hY : 0 < Y)
    (hv : ∀ x ∈ S, r ≤ ‖v x‖ ∧ ‖v x‖ ≤ Y)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist (v x) (v y)) :
    (S.card : ℝ) * r ^ D ≤ (4 * Y) ^ D := by
  let U := ball (0 : Fin D → ℝ) (2 * Y)
  let F (x : α) := ball (v x) (r / 2)
  have hs : (⋃ x ∈ S, F x) ⊆ U := by
    refine Set.iUnion₂_subset fun x hx z hz => mem_ball.mpr ?_
    have h : dist z (v x) < r / 2 := mem_ball.mp hz
    obtain ⟨hx₁,hx₂⟩ := hv x hx
    refine (dist_triangle z (v x) 0).trans_lt ?_
    rw [dist_zero_right]
    linarith
  have hd : Set.PairwiseDisjoint (↑S) F := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z h₁ h₂ => ?_
    have he := (hsep x hx y hy hxy).trans (dist_triangle _ z _)
    rw [dist_comm (v x)] at he
    linarith [show dist z (v x) < r / 2 from mem_ball.mp h₁,
      show dist z (v y) < r / 2 from mem_ball.mp h₂]
  have hf (x : α) : volume (F x) = ENNReal.ofReal (r ^ D) := by
    unfold F
    rw [Real.volume_pi_ball _ (by positivity), Fintype.card_fin, mul_div_cancel₀ _
      (by norm_num : (2:ℝ) ≠ 0)]
  have hu : volume U = ENNReal.ofReal ((4 * Y) ^ D) := by
    unfold U
    rw [Real.volume_pi_ball _ (by positivity), Fintype.card_fin,
      show 2 * (2 * Y) = 4 * Y by ring]
  have h := measureReal_mono (μ := volume) hs (by rw [hu]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun x _ => by rw [hf]; exact ENNReal.ofReal_ne_top)] at h
  simpa only [measureReal_def, hf, hu, ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ D),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (4 * Y) ^ D), Finset.sum_const,
    nsmul_eq_mul] using h

/-- A lattice-point bound uniform in the ideal, even if its norm grows with R. -/
theorem ideal_packing (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))
    (hΩ : Bornology.IsBounded Ω) (a b : 𝓞 K) (ha : a ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (((region e Ω R).filter (fun n => a*n+b ≠ 0 ∧ a*n+b ∈ I)).card : ℝ) ≤
        C * R ^ Module.finrank ℚ K / (Ideal.absNorm I : ℝ) := by
  obtain ⟨M,hM,hmb⟩ := hΩ.exists_pos_norm_le
  obtain ⟨L,hL,hlo⟩ := ideal_lower e
  let f : 𝓞 K →+ (Fin (Module.finrank ℚ K) → ℝ) :=
    { toFun := fun n => vec e (a*n)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  obtain ⟨B,hB,hf⟩ := linear_cost e f
  let A := B * M + ‖vec e b‖
  have hA : 0 < A := by unfold A; positivity
  let D := Module.finrank ℚ K
  have hD : 0 < D := Module.finrank_pos
  refine ⟨(4 * A * L) ^ D, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hp := zero_lt_one.trans hR
  intro I hI
  let N := (Ideal.absNorm I : ℝ)
  have hN : 0 < N := by
    have hne : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI
    unfold N
    exact_mod_cast Nat.pos_of_ne_zero hne
  let r := N ^ ((D : ℝ)⁻¹) / L
  have hr : 0 < r := by unfold r; positivity
  have hN' : (r * L) ^ D = N := by
    unfold r
    rw [div_mul_cancel₀ _ hL.ne', Real.rpow_inv_natCast_pow hN.le hD.ne']
  have hl (z : 𝓞 K) (hz : z ∈ I) (hz' : z ≠ 0) : r ≤ ‖vec e z‖ := by
    by_contra! h
    have hlt : (L * ‖vec e z‖) ^ D < (r * L) ^ D := by
      rw [mul_comm r L]
      exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h hL) (by positivity) hD.ne'
    rw [hN'] at hlt
    exact (not_lt_of_ge (hlo I z hz hz')) hlt
  let S := (region e Ω R).filter (fun n => a*n+b ≠ 0 ∧ a*n+b ∈ I)
  let v (n : 𝓞 K) := vec e (a*n+b)
  have hv (n : 𝓞 K) (hn : n ∈ S) : r ≤ ‖v n‖ ∧ ‖v n‖ ≤ A * R := by
    obtain ⟨hn',hne,hmem⟩ := Finset.mem_filter.mp hn
    refine ⟨hl _ hmem hne, ?_⟩
    have hnorm := region_vec_bound e Ω hΩ hmb hp hn'
    unfold v
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ B * (M * R) + ‖vec e b‖ * R :=
        add_le_add ((hf n).trans (mul_le_mul_of_nonneg_left hnorm hB.le))
          (le_mul_of_one_le_right (norm_nonneg _) hR.le)
      _ = A * R := by unfold A; ring
  have hsep (n : 𝓞 K) (hn : n ∈ S) (m : 𝓞 K) (hm : m ∈ S) (hne : n ≠ m) :
      r ≤ dist (v n) (v m) := by
    unfold v
    rw [dist_eq_norm, ← map_sub]
    apply hl
    · exact I.sub_mem (Finset.mem_filter.mp hn).2.2 (Finset.mem_filter.mp hm).2.2
    · exact sub_ne_zero.mpr fun heq => hne (mul_left_cancel₀ ha (add_right_cancel heq))
  have hpack := pack_separated S v hr (mul_pos hA hp) hv hsep
  apply (le_div_iff₀ hN).mpr
  calc
    (S.card : ℝ) * N = (S.card : ℝ) * r ^ D * L ^ D := by
      rw [← hN', mul_pow, mul_assoc]
    _ ≤ (4 * (A * R)) ^ D * L ^ D := mul_le_mul_of_nonneg_right hpack (by positivity)
    _ = (4 * A * L) ^ D * R ^ D := by
      rw [← mul_pow, ← mul_pow, show 4 * (A * R) * L = 4 * A * L * R by ring]

end SarnakK
