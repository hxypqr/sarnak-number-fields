module

public import SarnakK.SignBridgeFace

/-!
# The one-vertex estimate for arbitrary finite difference laws

For k independent difference steps, repeated face elimination
raises the real correlation to the power 2^k. The multiplicative
differences left after the eliminations have exactly the original
step laws.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

set_option maxHeartbeats 1200000 in
theorem one_vertex (L : List (Law G)) (f : G → ℂ)
    {D : List G → G → ℂ} (hD : Dual L.length D) :
    (against L f D)^(2^L.length) ≤ mixed L f := by
  induction L generalizing f D with
  | nil =>
    have he : ∀ x, D [] x = 1 := hD
    simp only [List.length_nil,pow_zero,pow_one,against,steps_nil,he,mul_one,mixed_nil,le_refl]
  | cons μ L ih =>
    rw [List.length_cons,pow_succ' (2:ℕ),pow_mul]
    rw [List.length_cons] at hD
    obtain ⟨B,hb,ha⟩ := hD
    choose A hA he using ha
    refine (pow_le_pow_left₀ (sq_nonneg _) (against_step μ L f hb he) _).trans ?_
    rw [mixed_cons,diff,Law.pair_avg,Law.swap μ μ (fun r v => mixed L (vdiff f (r-v)))]
    refine (μ.power _ _).trans ?_
    refine (μ.mono (g := fun _ => μ.avg fun v => μ.avg fun r => mixed L (vdiff f (r-v)))
      (fun u => ?_)).trans_eq (μ.const _)
    refine (μ.power _ _).trans (μ.mono fun v => ?_)
    exact (μ.power _ _).trans (μ.mono fun r =>
      ih _ ((hA (u-v)).mix (hA (u-r)) (r-v)))

theorem mixed_nonneg (μ : Law G) (L : List (Law G)) (f : G → ℂ) (hf : UnitTest f) :
    0 ≤ mixed (μ::L) f :=
  (pow_nonneg (sq_nonneg (against (μ::L) f fun t => corner t f)) (2^L.length)).trans
    (by rw [← pow_mul,← pow_succ' (2:ℕ),← List.length_cons]
        exact one_vertex _ _ (Dual.factors hf _))

end SarnakK.DifferenceLaw
