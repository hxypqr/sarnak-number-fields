module

public import SarnakK.ExtraSquares
public import SarnakK.AnnulusTail
public import SarnakK.PeriodicFourier
public import SarnakK.CubePhase
public import SarnakK.LocalLimit
public import SarnakK.ArithmeticMain

/-!
# Single-form recovery from a single local order

For a shift d slide the window by the block Q_h - d. The remaining sign
in a block is exactly λ(n+i), so that the annulus and the local estimate
use the same base point n. Neither a limiting law nor prime replacement
is needed. The finite additive Fourier expansion treats every periodic
multiplier, even on the nonunit classes.
-/

@[expose] public section
namespace SarnakK
open Filter Topology MeasureTheory
open scoped Classical NumberField

variable {K ι κ : Type} [Field K] [NumberField K]
variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

private theorem slide_projection (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (r : ℕ) (hr : 2 ≤ r)
    (hloc : ∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0))
    (d : 𝓞 K) (ψ : 𝓞 K → ℂ)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hu : ∀ x, ‖ψ x‖ = 1)
    (φ : ℂ →+ ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      |φ (∑ n ∈ region e Ω R, ψ n * (weight .liouville (n + d) : ℂ))| ≤
        ε * R ^ Module.finrank ℚ K := by
  let C := (2 : ℝ) ^ Module.finrank ℚ K
  have hC : 0 < C := by unfold C; positivity
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L, ht, hL⟩ := ((annulus_tail e Ω hΩ δ hδ).and (eventually_gt_atTop 1)).exists
  obtain ⟨h, hm, hh⟩ := ((regularLocal_of_limsup e r hr L hL (hloc L hL) δ hδ).and
    (eventually_gt_atTop (0 : ℕ))).exists
  let Q := cube e h
  let τ : 𝓞 K ↪ 𝓞 K := ⟨fun x => x - d, fun x y hxy => by
    simpa using congrArg (fun z => z + d) (show x - d = y - d from hxy)⟩
  let B := Q.map τ
  let u (n : 𝓞 K) := φ (ψ n * (weight .liouville (n + d) : ℂ))
  have hu' (n : 𝓞 K) : |u n| ≤ 1 := by
    refine (hφ _).trans ?_
    rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_weight_le_one _ _
  have hcard : 0 < (Q.card : ℝ) := by
    unfold Q
    rw [card_cube]
    exact_mod_cast pow_pos hh (Module.finrank ℚ K)
  let F (n i : 𝓞 K) := weight .liouville (n+i)
  let U (n : 𝓞 K) := boxUniformity Q r (F n)
  have hblock (n : 𝓞 K) : |∑ i ∈ B, u (n+i)| ≤ C * U n * Q.card := by
    have heq : (∑ i ∈ B, u (n+i)) =
        φ (ψ (n-d) * ∑ i ∈ Q, ψ i * (F n i : ℂ)) := by
      unfold B
      rw [Finset.sum_map, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change φ (ψ (n+(i-d)) * (weight .liouville (n+(i-d)+d) : ℂ)) = _
      rw [← mul_assoc, ← hψ, show n - d + i = n + (i-d) by abel,
        show n + (i-d) + d = n+i by abel]
    rw [heq]
    refine (hφ _).trans ?_
    rw [norm_mul, hu, one_mul]
    have hc := cube_phase_bound e hh r hr (F n) ψ hψ hu
    rw [norm_div, Complex.norm_natCast] at hc
    exact (div_le_iff₀ hcard).mp hc
  filter_upwards [ht, hm, (regular_region e Ω hΩ hb).slide B (half_pos hε),
    eventually_gt_atTop (0 : ℝ)] with R htail hmain hslide hR
  let A := region e Ω R
  let T := annulus K L R
  let V := R ^ Module.finrank ℚ K
  have hV : 0 < V := pow_pos hR _
  have hsum : ∑ n ∈ A, U n ≤ δ * V + δ * V := by
    have h₁ : ∑ n ∈ A \ T, U n ≤ δ * V := by
      refine le_trans ?_ htail
      calc
        _ ≤ ∑ _n ∈ A \ T, (1 : ℝ) := Finset.sum_le_sum fun n _ =>
          (le_abs_self _).trans (boxUniformity_abs_le_one Q r (F n)
            (fun _ => abs_weight_le_one _ _))
        _ = _ := by simp [A, T]
    have h₂ : ∑ n ∈ A ∩ T, U n ≤ δ * V := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (show A ∩ T ⊆ T from Finset.inter_subset_right)
        (fun n _ _ => boxUniformity_nonneg Q (show 0 < r by omega) (F n))).trans ?_
      exact ((div_lt_iff₀ hV).mp (abs_lt.mp hmain).2).le
    have hsplit : A \ (A ∩ T) = A \ T := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have he := Finset.sum_sdiff (show A ∩ T ⊆ A from Finset.inter_subset_left) (f := U)
    rw [hsplit] at he
    exact he.ge.trans (add_le_add h₁ h₂)
  have hs := hslide u hu'
  unfold B at hs
  rw [Finset.card_map] at hs
  rw [map_sum]
  apply le_of_mul_le_mul_left _ hcard
  refine hs.trans ?_
  calc
    _ ≤ (∑ n ∈ A, C * U n * Q.card) + ε / 2 * V * Q.card :=
      add_le_add (Finset.sum_le_sum (fun n _ => hblock n)) le_rfl
    _ = C * (∑ n ∈ A, U n) * Q.card + ε / 2 * V * Q.card := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ C * (δ * V + δ * V) * Q.card + ε / 2 * V * Q.card :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC.le)
        hcard.le) le_rfl
    _ = (Q.card : ℝ) * (ε * V) := by unfold δ; field_simp; ring

theorem phase_shift_of_local (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (r : ℕ) (hr : 2 ≤ r)
    (hloc : ∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0))
    (d : 𝓞 K) (ψ : 𝓞 K → ℂ)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hu : ∀ x, ‖ψ x‖ = 1) :
    Tendsto (fun R : ℝ =>
      (∑ n ∈ region e Ω R, ψ n * (weight .liouville (n+d) : ℂ)) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := slide_projection e Ω hΩ hb r hr hloc d ψ hψ hu
  let re : ℂ →+ ℝ := { toFun := Complex.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let im : ℂ →+ ℝ := { toFun := Complex.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  filter_upwards [hp re Complex.abs_re_le_norm (ε/4) (by positivity),
    hp im Complex.abs_im_le_norm (ε/4) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with R h₁ h₂ hR
  have hV : 0 < R ^ Module.finrank ℚ K := pow_pos hR _
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV,
    div_lt_iff₀ hV]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_le_add h₁ h₂).trans_lt ?_)
  linarith only [mul_pos hε hV]

theorem periodic_shift_of_local (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (r : ℕ) (hr : 2 ≤ r)
    (hloc : ∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0))
    (d : 𝓞 K) :
    CancelsPeriodic e Ω (fun n => (weight .liouville (n+d) : ℂ)) := by
  intro c hc
  obtain ⟨α, t, b, ψ, hψ, hu, he⟩ := periodic_fourier hc
  have h := tendsto_finsetSum t (fun j _ =>
    (phase_shift_of_local e Ω hΩ hb r hr hloc d (ψ j) (hψ j) (hu j)).const_mul (b j))
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  simp only [he, Finset.sum_mul, mul_assoc, Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
  exact Finset.sum_comm

theorem single_shift_family (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (r : ℕ) (hr : 2 ≤ r)
    (hloc : ∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0))
    (s : Finset ι) (hs : s.card = 1) : ShiftFamily e Ω s := by
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
  intro d _ c hc
  simp only [Finset.prod_singleton]
  exact periodic_shift_of_local e Ω hΩ hb r hr hloc (d j) c hc

/-- The entire one-form case, with arbitrary extra squarefree conditions. -/
theorem single_affine_of_local (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (r : ℕ) (hr : 2 ≤ r)
    (hloc : ∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage e r L h) atTop) atTop (𝓝 0))
    (a b : 𝓞 K) (ha : a ≠ 0) (w : Weight)
    (t : Finset κ) (u v : κ → 𝓞 K) (hu : ∀ j ∈ t, u j ≠ 0) :
    CancelsPeriodic e Ω (fun n => (∏ j ∈ t, (squarefreeInd (u j*n+v j) : ℂ)) *
      (weight w (a*n+b) : ℂ)) := by
  refine insert_squarefree_family e Ω hΩ _ (fun n => ?_) ?_ t u v hu
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_weight_le_one _ _
  · intro c hc
    let s : Finset Unit := {()}
    have hf := single_shift_family e Ω hΩ hb r hr hloc s (Finset.card_singleton _)
    have hx := mixed_of_shifts e Ω hΩ s (Finset.singleton_nonempty _) hf
      (fun _ => a) (fun _ => b) (fun _ _ => ha)
      (fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim) c hc (fun _ => w)
    simpa only [s, Finset.prod_singleton] using hx

/-- The remaining shift problem now starts at two signed forms. -/
def MultiShiftRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (E : Coordinates K) (r : ℕ), 2 ≤ r →
    (∀ L : ℝ, 1 < L →
      Tendsto (fun h => limsup (localAverage E r L h) atTop) atTop (𝓝 0)) →
    ∀ U : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded U →
      volume (frontier U) = 0 →
    ∀ {α : Type} (s : Finset α), 2 ≤ s.card → s.card ≤ r + 1 → ShiftFamily E U s

theorem recovery_iff_multi_shift : RecoveryTarget K ↔ MultiShiftRecovery K := by
  rw [recovery_iff_shift]
  constructor
  · intro h E r hr hl U hU hb α s hs hk
    exact h E r hr hl U hU hb s (Finset.card_pos.mp (by omega)) hk
  · intro h E r hr hl U hU hb α s hs hk
    have hp := Finset.card_pos.mpr hs
    by_cases he : s.card = 1
    · exact single_shift_family E U hU hb r hr hl s he
    · exact h E r hr hl U hU hb s (by omega) hk

/-- Only the multi-point part of fixed-order recovery is required here. -/
theorem both_of_short_and_multi (hshort : ShortBoxTarget K) (hmulti : MultiShiftRecovery K) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_even_recovery hshort (evenRecovery_of_recovery (recovery_iff_multi_shift.mpr hmulti))

end SarnakK
