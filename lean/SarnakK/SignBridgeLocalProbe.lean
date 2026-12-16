module

public import SarnakK.SignBridgeProbes
public import SarnakK.SignBridgeCellMass
public import SarnakK.RowSignWeights

/-!
# Turning marked rows into a lower bound on the averaged Gowers power
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {k N n : ℕ} {P : Finset (𝓞 K)} [∀ p, Fintype (PrimeAlphabet P p)]
    {η t a B ρ : ℝ} {F : ↥(cube e N) → ℂ}

theorem LocalProbe.density_bound (h : LocalProbe e S k P N (n+1) t η)
    (hρ : 0 ≤ ρ) (hF : unit F) :
    η * density ρ (strong (cubeClasses e P N) (cutRows e S k P N) F (t/8)) ≤
      ρ * P.card * (𝔼 p : ↥P, sliceAverage (cube e N) p.val (n+1) (extendWord F)) := by
  by_cases hp : P.Nonempty
  · have := hp.to_subtype
    have hc : 0 < (Fintype.card ↥P : ℝ) := by positivity
    rw [density,← Fintype.card_coe P,Fintype.expect_eq_sum_div_card,mul_assoc ρ,
      mul_div_cancel₀ _ hc.ne',mul_left_comm η ρ]
    refine mul_le_mul_of_nonneg_left ?_ hρ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [sliceAverage,Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    split
    next hs =>
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (h F hF p r hs) (by positivity)
    next =>
      rw [mul_zero,pow_succ (2:ℕ),pow_mul]
      exact div_nonneg (sq_nonneg _) (by positivity)
  · have : IsEmpty ↥P := ⟨fun p => hp ⟨p.val,p.property⟩⟩
    simp [density,Finset.not_nonempty_iff_eq_empty.mp hp]

theorem LocalProbe.many (h : LocalProbe e S k P N (n+1) t η)
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hb : ρ * P.card ≤ B) (hη : 0 < η) (ht : 0 < t)
    (hF : unit F)
    (hs : t/8 < a * density ρ (strong (cubeClasses e P N) (cutRows e S k P N) F (t/8))) :
    1 ≤ (8 * a * B * η⁻¹ * t⁻¹) *
      (𝔼 p : ↥P, sliceAverage (cube e N) p.val (n+1) (extendWord F)) := by
  have hn : 0 ≤ 𝔼 p : ↥P, sliceAverage (cube e N) p.val (n+1) (extendWord F) :=
    Finset.expect_nonneg fun _ _ => sliceAverage_nonneg _ _ _ _
  have hu := mul_le_mul_of_nonneg_left ((h.density_bound hρ hF).trans
    (mul_le_mul_of_nonneg_right hb hn)) ha.le
  have hv := mul_lt_mul_of_pos_left hs hη
  rw [mul_left_comm η a] at hv
  have hw := hv.trans_le hu
  field_simp
  linarith only [hw]

end SarnakK.PrimeTransfer.MarkWave
