module

public import SarnakK.SeedLabelCost

/-!
# A uniform budget for all the fixed tests in the initial message
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

theorem message_bound_real {Q X B d s u v : ℝ}
    (hQ : 1 ≤ Q) (hX : 4 ≤ X) (hB : B ≤ Q*X)
    (hd : d ≤ B*X) (hs : s ≤ B*X) (hd₀ : 0 ≤ d) (hs₀ : 0 ≤ s)
    (hu : u ≤ X) (hv : v ≤ X) :
    Real.log 2 + (d+s)*u + d*v ≤ Q*X^4 := by
  have hq : 0 ≤ Q := by linarith
  have hx : 1 ≤ X := by linarith
  have hx₀ := zero_le_one.trans hx
  have hh := mul_le_mul_of_nonneg_right hB hx₀
  have hz : 1 ≤ Q*X^3 := one_le_mul_of_one_le_of_one_le hQ (one_le_pow₀ hx)
  calc
    _ ≤ Q*X^3 + (Q*X*X+Q*X*X)*X + (Q*X*X)*X := by
      apply add_le_add
      · apply add_le_add
        · linarith only [hz,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
        · exact (mul_le_mul_of_nonneg_left hu (add_nonneg hd₀ hs₀)).trans
            (mul_le_mul_of_nonneg_right (add_le_add (hd.trans hh) (hs.trans hh)) hx₀)
      · exact (mul_le_mul_of_nonneg_left hv hd₀).trans (mul_le_mul_of_nonneg_right (hd.trans hh) hx₀)
    _ = Q*X^3*4 := by ring
    _ ≤ Q*X^3*X := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by ring

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem scale_one (K : Type) [Field K] [NumberField K] (m : ℕ) :
    1 ≤ (normScale K m:ℝ) := by
  rw [normScale,Nat.cast_pow]
  exact one_le_pow₀ (by exact_mod_cast (base_gt K).le)

theorem Prepared.message_bound (hg : 0 < γ) (h : Suitable n R ℓ α)
    (hl : γ+1 ≤ ℓ) (hb : (base K:ℝ)^2 ≤ P.D.m) (hb' : 4*Real.log (base K) ≤ P.D.m)
    (η : ProductIndex K → (𝓞 K)ˣ) {p : ℕ} (hp : payloadConstant K p ≤ P.D.m) :
    Real.log (2 * (((P.cut hg h).seed η).messageBound p (normCap K P.D.m) : ℝ)) ≤
      (normScale K P.D.m:ℝ) * (allowance P.D.m)^4 := by
  obtain ⟨hd,hs⟩ := P.labels η hg h hl
  have hn : 4 ≤ n := by have := h.start; omega
  have hm := P.valid
  have h4 : 4 ≤ allowance P.D.m := by
    have h' : (4:ℝ) ≤ P.D.m := by
      rw [P.order]
      exact_mod_cast (show 2^2 ≤ (2:ℕ)^n from Nat.pow_le_pow_right (by decide) (by omega))
    exact h'.trans (allowance_linear _)
  have hc : (normCap K P.D.m:ℝ) ≤ (normScale K P.D.m:ℝ) * allowance P.D.m := by
    rw [cap_scale]
    exact mul_le_mul_of_nonneg_left (hb.trans (allowance_linear _)) (Nat.cast_nonneg _)
  have hlog := cap_log (show 1 ≤ P.D.m by omega) hb'
  exact (P.message_log (P.cut hg h) η p).trans
    (message_bound_real (scale_one K _) h4 hc hd hs (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (hlog.trans (power_allowance P.order hn (by omega)))
      ((payload_bound P.one hp hlog).trans (power_allowance P.order hn (by omega))))

end SarnakK.Seed
