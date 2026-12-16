module

public import SarnakK.AnalyticKBridge

/-! # One conductor bound for all unitary characters, including the polar family -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set Filter Topology PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

/-- Keep the two polar factors during interpolation. On the target strip
the unwanted factor is bounded below, even for arbitrarily large twists. -/
theorem CompletedHecke.uniform (h : CompletedHecke K) {A : ℝ}
    (hA : 1 ≤ A) (ha : RightBound K A)
    {b : ℕ} (hb : 0 < b) {φ : V → ℂ} (hφ : Angular φ)
    {M : ℝ} (hm : 1 ≤ M) (hM : ArchHeight φ M)
    {χ : HeckeCharacter K} (hr : MatchesRay b φ χ) (D : Regularized χ)
    {z : ℂ} (hz : z.re ∈ Icc (7/8) (25/8)) :
    ‖D.F z‖ ≤ 2 * A * (discrBase K)^2 * 12^(2*dK+2) * (conductorBound K b M z)^4 := by
  obtain ⟨P,f,ε,ρ,Ξ,hP,hf,hε,hρ,hd,hg,he⟩ := h χ
  have hB := hP.bound hr hm hM
  have hq := hf.scale_pos
  have hf' : conductorScale f ≤ discrBase K * (b:ℝ)^dK :=
    mul_le_mul (le_max_right _ _) (hf.bound hb hφ hr) (Nat.cast_nonneg _) discrBase_pos.le
  let C := A * (discrBase K * (b:ℝ)^dK)^2
  let k := 2*dK + 2
  have hA' := zero_lt_one.trans_le hA
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hC : A ≤ C := le_mul_of_one_le_right hA'.le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_discrBase (one_le_pow₀ hb')))
  have hC' := hA'.le.trans hC
  have hL (s : ℂ) (hs : 1 < s.re) :
      P.decomplete (conductorScale f) Ξ s =
        (∑' J, idealTerm χ s J) * completionPoles ρ s :=
    InfinityType.decomplete_right hq hs (he s hs).1
  have h₀ (s : ℂ) (hw : s.re = -3/2 ∨ s.re = 4) :
      ‖P.decomplete (conductorScale f) Ξ s‖ ≤ C * 2^k * (3+M+|s.im|)^k := by
    have hp := completionPoles_edge hρ hr hm hM hw
    rw [mul_assoc, ← mul_pow, show k = 2*dK + 2 from rfl, pow_add,← mul_assoc C]
    rcases hw with hw | hw
    · have hw' : 5/4 ≤ (1-s).re := by rw [sub_re,one_re,hw]; norm_num
      have hl := (he (1-s) (by linarith)).2
      rw [sub_sub_cancel] at hl
      rw [InfinityType.decomplete_left hq hε hl, norm_mul]
      refine mul_le_mul ?_ hp (norm_nonneg _) (by positivity)
      refine (P.left_edge hB hq hε hw (ha χ⁻¹ _ hw')).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hf' 2) (by positivity)).trans_eq ?_
      unfold C
      ring
    rw [hL s (by linarith),norm_mul]
    exact mul_le_mul ((ha χ _ (by linarith)).trans (hC.trans (le_mul_of_one_le_right hC'
      (one_le_pow₀ (by linarith [abs_nonneg s.im]))))) hp (norm_nonneg _) (by positivity)
  have hz' : z.re ∈ Icc (-3/2) 4 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hd' := P.decomplete_entire hq hd
  have h₁ := (P.decomplete_strip hq hg).polynomial hd' hm
    (mul_nonneg hC' (by positivity)) k h₀ hz'
  rw [D.decomplete_eq hρ hd' hL, norm_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left (dualPole_lower ρ hz.1) (norm_nonneg (D.F z))).trans h₁
  have h₃ : 1 ≤ 3+M+|z.im| := by linarith [abs_nonneg z.im]
  have hk : k ≤ dK * 4 := by
    have hdK : 1 ≤ dK := Module.finrank_pos
    unfold k
    omega
  have hc : C ≤ A * (discrBase K)^2 * ((b:ℝ)^dK)^4 := by
    unfold C
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hb') (by decide)) (sq_nonneg _))
      hA'.le
  calc
    ‖D.F z‖ ≤ 2 * (C * 2^k * 6^k * (3+M+|z.im|)^k) := by linarith
    _ ≤ 2 * (A * (discrBase K)^2 * ((b:ℝ)^dK)^4 * 2^k * 6^k * (3+M+|z.im|)^(dK*4)) := by
      have hp := discrBase_pos (K:=K)
      gcongr
    _ = _ := by
      have h12 : (12:ℝ)^k = 2^k * 6^k := by rw [← mul_pow]; norm_num
      unfold conductorBound
      rw [h12,pow_mul,mul_pow ((b:ℝ)^dK)]
      ring

/-- No separate Dedekind convexity estimate or uncompleted growth input. -/
theorem CompletedHecke.conductor (h : CompletedHecke K) (H : Hypothesis K) :
    ConductorEstimate K := by
  obtain ⟨A,hA,ha⟩ := right_bound H
  have ha' := zero_lt_one.trans_le hA
  refine ⟨2*A*(discrBase K)^2*12^(2*dK+2),by positivity,4,?_⟩
  intro b hb φ hφ M hm hM χ hr D z hz
  exact h.uniform hA ha hb hφ hm hM hr D hz

end SarnakK.Hecke
