module

public import SarnakK.SignBridgeRecover
public import SarnakK.SignBridgeCellCutoff

/-!
# Detection on all sufficiently long cells
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]

open DifferenceLaw

set_option maxHeartbeats 1000000 in
theorem long_detection (A : BallSupply K) (e : Coordinates K) (n : ℕ) :
    ∃ B M : ℝ, 0 < B ∧ 0 < M ∧ ∀ᶠ i : ℕ in atTop,
      ∀ {S : Set (𝓞 K → ℂ)} {k u z : ℕ} {η a τ : ℝ}
        {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)] {ξ : ℝ} {h : ℕ}
        {W : Set (↥(cube e (2^i*h)) → ℂ)},
      0 < u → u ≤ i → 0 < z → z ≤ i → 0 < η → 0 < a →
      3 * (8 * a * B * η⁻¹ * u)^(2^cost (n+1)) * M ≤ (z:ℝ) →
      A.Cell i ξ (u:ℝ)⁻¹ P → 2^i*(i+1)^7 ≤ h →
      LocalProbe e S k P (2^i*h) (n+1) (u:ℝ)⁻¹ η →
      GlobalProbe e (2^i*h) (rank (n+1)) W (z:ℝ)⁻¹ τ →
      DetectRows (cubeClasses e P (2^i*h)) (cutRows e S k P (2^i*h))
        W (u:ℝ)⁻¹ τ (ratio K i) a := by
  obtain ⟨B,hB,hb⟩ := cells_bounded A
  obtain ⟨M,hM,hm⟩ := slice_concat e n
  refine ⟨B,M,hB,hM,?_⟩
  filter_upwards [hb,cell_count_threshold A,eventually_ge_atTop ⌈M⌉₊] with i hb' hn hi
  intro S k u z η a τ P hP ξ h W hu hui hz hzi hη ha hcost hc hh hl hg F hF hs
  have hcard : i ≤ P.card := hn hu hui hc
  have hi' : 0 < i := hu.trans_le hui
  obtain ⟨h₁,h₂⟩ := long_scale hi' hh
  have hN : 0 < 2^i*h := lt_of_lt_of_le (by positivity) h₁
  have hcmp : M * ((2^i:ℕ):ℝ)^2 ≤ ((2^i*h:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_le.mp hi) (by positivity)).trans
      (by exact_mod_cast h₁)
  have hrow := hl.many (ratio_pos (K := K) i).le ha (hb' hc) hη (by positivity) hF hs
  rw [inv_inv] at hrow
  have hz' : 0 < (z:ℝ) := by positivity
  have he₁ : (((2^i:ℕ):ℝ)^2 / ((2^i*h:ℕ):ℝ)) ≤ (z:ℝ)⁻¹ := h₂.trans (by
    simpa only [one_div] using one_div_le_one_div_of_le hz' (Nat.cast_le.mpr hzi))
  have he₂ : 1 / (P.card:ℝ) ≤ (z:ℝ)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hz' (Nat.cast_le.mpr (hzi.trans hcard))
  exact hg F hF (recover_norm (by positivity) hM hz' (by positivity)
    (cube_power_nonneg e hN n (extendWord F)) hrow
    (hm A (2^i) (2^i*h) hcmp P hc.1 hc.2.1 (extendWord F) (extendWord_unit hF))
    he₁ he₂ hcost (by exact_mod_cast hz))

end SarnakK.PrimeTransfer.MarkWave
