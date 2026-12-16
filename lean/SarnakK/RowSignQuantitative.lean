module

public import SarnakK.RowSignInverse
public import SarnakK.RowSignProbeWhere

/-!
# Quantitative transfer from intervals to complex Fourier and nilsequence probes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField Filter PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open Hecke

private theorem mul_power_inverse {M z p : ℕ} (hM : 0 < M) (hp : 0 < p) :
    (M:ℝ) * (((M*z : ℕ):ℝ)⁻¹)^p ≤ ((z:ℝ)⁻¹)^p := by
  have h : (M : ℝ) ≤ M^p := by exact_mod_cast Nat.le_self_pow hp.ne' M
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← mul_pow,Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

private theorem split_inverse (n : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ z : ℕ, 0 < z →
      ∀ {A G : Type} [AddCommGroup A] [AddCommGroup G]
      [Fintype G] {B : Finset A} {ρ : A →+ G}, PreservesDiff B ρ →
      ∀ f : A → ℂ, (z : ℝ)⁻¹ ≤ complexBoxUniformity B (n+1) f →
        ((M*z:ℕ):ℝ)⁻¹ ≤ boxUniformity B (n+1) (fun x => (f x).re) ∨
        ((M*z:ℕ):ℝ)⁻¹ ≤ boxUniformity B (n+1) (fun x => (f x).im) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*cubeSplitCost n)
  have hc := cubeSplitCost_pos n
  have hp : 0 < M := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 2*cubeSplitCost n).trans hM)
  refine ⟨M,hp,?_⟩
  intro z hz A G _ _ _ B ρ hB f hu
  let m := 2^(n+1)
  have hm : 0 < m := by unfold m; positivity
  by_contra! h
  have hr := pow_lt_pow_left₀ h.1 (boxUniformity_nonneg _ (Nat.succ_pos n) _) hm.ne'
  have hi := pow_lt_pow_left₀ h.2 (boxUniformity_nonneg _ (Nat.succ_pos n) _) hm.ne'
  have hh := (pow_le_pow_left₀ (by positivity) hu m).trans (complexBoxUniformity_parts hB n f)
  apply hh.not_gt
  refine (mul_lt_mul_of_pos_left (add_lt_add hr hi) hc).trans_le ?_
  rw [← two_mul,← mul_assoc,mul_comm _ 2]
  exact (mul_le_mul_of_nonneg_right hM.le (by positivity)).trans
    (mul_power_inverse (z := z) hp hm)

variable {K : Type} [Field K] [NumberField K]

private theorem digit_count (e : Coordinates K) (s : ℕ) {H : ℕ} (hH : 0 < H) :
    (cubesIn (intSegment ((4 * H) ^ Module.finrank ℚ K)) s).card ≤
      (4 * (s+1)) ^ (Module.finrank ℚ K * (s+1)) * (cubesIn (cube e H) s).card := by
  let d := Module.finrank ℚ K
  let N := (4 * H) ^ d
  have hcard : (cubesIn (intSegment N) s).card ≤ N ^ (s+1) := by
    refine (Finset.card_le_univ _).trans ?_
    simp [card_intSegment, pow_succ, mul_comm]
  refine hcard.trans ?_
  unfold N
  rw [← pow_mul, mul_pow, mul_pow (4 : ℕ) (s+1), mul_assoc]
  exact Nat.mul_le_mul_left _ (cubesIn_scale_le e s H hH)

private theorem digit_pairing {G : Type} [AddCommGroup G] {B : Finset G} {ρ : G →+ ℤ}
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

private theorem digit_probe (e : Coordinates K) {s H z u : ℕ} (hH : 0 < H) (hu' : u ≤ H)
    (hs : 2 ≤ s) (hz : 0 < z) {T : Finset Letter}
    (hi : IntervalProbe s ((4 * (s+1)) ^ (Module.finrank ℚ K * (s+1)) * z) u T)
    (f : 𝓞 K → ℝ) (hf : ∀ x, |f x| ≤ 1) (hu : (z:ℝ)⁻¹ ≤ boxUniformity (cube e H) s f) :
    ∃ v ∈ pulledTests e (fun _ => signals T) 0,
      (u:ℝ)⁻¹ / 2 ≤ ‖𝔼 x ∈ cube e H, (f x : ℂ) * v x‖ := by
  let d := Module.finrank ℚ K
  let N := (4*H)^d
  let M := (4 * (s+1)) ^ (d * (s+1))
  let C := (M:ℝ)
  have hM : 0 < M := by unfold M; positivity
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < d := Module.finrank_pos
  have hlen : u ≤ N := hu'.trans ((show H ≤ 4*H by omega).trans (Nat.le_self_pow hd.ne' (4*H)))
  let B := cube e H
  let ρ := digitMap e H
  let g (t : ℤ) := (extendZero B ρ (fun x => (f x : ℂ)) t).re
  have hg (t : ℤ) : |g t| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans (extendZero_norm_le _ (fun x _ => ?_) _)
    simpa using hf x
  have hρ : ∀ x ∈ B, ρ x ∈ intSegment N := fun _ hx => digit_mem e hH hx
  have hb := digit_preserves e hH
  have hN : 0 < N := by unfold N; positivity
  have hcard : 0 < B.card := by unfold B; rw [card_cube]; positivity
  have hs' : 0 < s := by omega
  have hpow := interval_normalization hb hN hρ s hs' f
  have hcount : ((cubesIn (intSegment N) s).card : ℝ) ≤
      C * ((cubesIn B s).card : ℝ) := by
    unfold C M
    exact_mod_cast digit_count e s hH
  have hpos : 0 < ((cubesIn B s).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (cubesIn_nonempty (Finset.card_pos.mp hcard) s)
  have hθ : ((M*z:ℕ):ℝ)⁻¹ ≤ boxUniformity (intSegment N) s g := by
    let m := 2^s
    have hm : 0 < m := by unfold m; positivity
    have hv := boxUniformity_nonneg (intSegment N) hs' g
    by_contra! h
    have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hv hm.ne') hC
    have hh := (ht.trans_le (mul_power_inverse (z := z) hM hm)).trans_le
      (pow_le_pow_left₀ (by positivity) hu m)
    have ha := mul_lt_mul_of_pos_left hh hpos
    rw [← mul_assoc,mul_comm _ C] at ha
    exact ha.not_ge (hpow.symm.trans_le (mul_le_mul_of_nonneg_right hcount (pow_nonneg hv m)))
  obtain ⟨w,hw,hwg⟩ := hi N hlen g hg hθ
  refine ⟨fun x => w (ρ x),Or.inr ⟨H,w,hw,rfl⟩,hwg.trans ?_⟩
  have hsize : B.card ≤ (intSegment N).card := by
    have hcard' : (B.image ρ).card = B.card := Finset.card_image_of_injOn hb.injOn
    rw [← hcard']
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hρ)
  unfold g
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, digit_pairing hb hρ,
    norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hcard)
    (by exact_mod_cast hsize)

/-- All losses in the digit encoding and in taking real components occur
inside the argument of the interval bound. The side threshold and the
reciprocal output correlation can therefore use that same bound. -/
theorem QuantitativeInverseAt.probe {Ψ : Presentation → ℕ → Prop}
    {s : ℕ} (h : QuantitativeInverseAt Ψ s) (hs : 2 ≤ s) (e : Coordinates K) {Φ : Finset Letter → ℕ → Prop}
    (hΦ : ∀ T : Finset Letter, ∀ u : ℕ, (∀ b ∈ T, Ψ b.data u) → Φ T u) :
    QuantitativeProbeAt e Φ s := by
  intro z hz hz'
  cases s with
  | zero => omega
  | succ m =>
    obtain ⟨C,hC⟩ := h.finite
    obtain ⟨M,hM,hsp⟩ := split_inverse m
    let D := (4 * (m+1+1)) ^ (Module.finrank ℚ K * (m+1+1))
    have hD : 0 < D := by unfold D; positivity
    let Z (n : ℕ) := D * (M*z n)
    have hZ : TowerBound Z :=
      (TowerBound.const D).mul ((TowerBound.const M).mul hz)
    have hZ' (n : ℕ) : 0 < Z n := Nat.mul_pos hD (Nat.mul_pos hM (hz' n))
    let u (n : ℕ) := inverseBound C (Z n)
    have hu : TowerBound u := inverseBound_tower hZ C
    have hp (n : ℕ) : 0 < u n := inverseBound_pos C (Z n)
    choose T hT ht hI using fun n => hC (Z n) (hZ' n)
    refine ⟨fun n => withConjugates (T n),u,u,fun n => (u n:ℝ)⁻¹,hu,hu,
      fun n => inv_pos.mpr (Nat.cast_pos.mpr (hp n)),
      ⟨u,hu,fun n => (inv_inv (u n:ℝ)).le⟩,fun n => SmallLetter.withConjugates (hT n),
      fun n => ⟨u n,le_rfl,hΦ _ _ (letter_data_conjugates (Ψ := fun p => Ψ p (u n)) (ht n))⟩,?_⟩
    intro n N hN F hF hlarge
    have hpN := (hp n).trans_le hN
    have h₁ (x : 𝓞 K) : ‖extendWord F x‖ ≤ 1 := by
      by_cases hx : x ∈ cube e N
      · exact extendWord_unit hF _ hx
      · rw [extendWord,dite_eq_right hx,norm_zero]
        exact zero_le_one
    have hq : 0 < 2*N := by positivity
    have := modRing_finite K hq
    let _ := Fintype.ofFinite (ModRing K (2*N))
    have htest := digit_probe e hpN hN hs (Nat.mul_pos hM (hz' n)) (hI n)
    have hc : 0 < (cube e N).card := by rw [card_cube]; positivity
    rcases hsp _ (hz' n) (preservesDiff_cube e (q := 2*N) le_rfl) _ hlarge with hr|hi
    · obtain ⟨v,hv,he⟩ := htest _ (fun x => (Complex.abs_re_le_norm _).trans (h₁ x)) hr
      obtain ⟨w,hw,hscore⟩ := score_component_word F v
        (pulled_lattice_probe e N (T := fun _ => T n) hv) hc (Or.inl he)
      exact ⟨w,hw,latticeProbes_unit hw,hscore⟩
    obtain ⟨v,hv,he⟩ := htest _ (fun x => (Complex.abs_im_le_norm _).trans (h₁ x)) hi
    obtain ⟨w,hw,hscore⟩ := score_component_word F v
      (pulled_lattice_probe e N (T := fun _ => T n) hv) hc (Or.inr he)
    exact ⟨w,hw,latticeProbes_unit hw,hscore⟩

theorem QuantitativeInverseWhere.probe {Ψ : Presentation → ℕ → Prop}
    (h : QuantitativeInverseWhere Ψ) (e : Coordinates K) {Φ : Finset Letter → ℕ → Prop}
    (hΦ : ∀ T : Finset Letter, ∀ u : ℕ, (∀ b ∈ T, Ψ b.data u) → Φ T u) :
    QuantitativeProbeWhere e Φ :=
  fun s hs => (h s hs).probe hs e hΦ

theorem QuantitativeInverse.probe (h : QuantitativeInverse) (e : Coordinates K) :
    QuantitativeProbe e :=
  (QuantitativeInverseWhere.probe h e (Φ := fun _ _ => True)
    (fun _ _ _ => trivial)).probe

end SarnakK.Malcev
