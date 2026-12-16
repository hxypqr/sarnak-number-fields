module

public import SarnakK.DyadicIndices
public import SarnakK.DyadicSupport
public import SarnakK.DyadicTransfer
public import SarnakK.RemoveLastMark

/-!
# An unmarked obstruction on a polynomial scale

The scale exponent k can be prescribed after the density threshold.
For a positive density of separated correlations the new harmonic
pairing stays large for a box whose k-th power fits in the original
side length. The averaging is inside a single prime box.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter NumberField SarnakK.Frequency
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def LocalPieces (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (H : ℕ) (F : 𝓞 K → ℂ) : Prop :=
  ∀ r ≤ H, ∀ z : 𝓞 K, (∀ t ∈ cube e r, F (z+t) = 0) ∨
    ∃ (y : 𝓞 K) (c : ℂ) (w : AdmissibleTests S), ‖c‖ = 1 ∧
      ∀ t ∈ cube e r, F (z+t) =
        if z+t-y ∈ cube e H then c * w.val (z+t-y) else 0

def scalePairing (P : Finset (𝓞 K)) (F : 𝓞 K → ℂ) (L Z : ℝ) : ℝ :=
  (harmonic (annulus K (4 * L) Z)
    (fun n => (weight .liouville n : ℂ)) (lower P F)).re

def DyadicGain (T : ℕ → Finset (𝓞 K)) : Prop :=
  ∀ (e : Coordinates K) (L : ℝ), 1 < L → ∀ (H : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto H atTop atTop → Tendsto X atTop atTop → Subpower H X →
    ∀ ρ : ℝ, 0 < ρ → ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    ∃ D : ℕ, 1 < D ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ᶠ j in atTop, ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) →
      SeparatedCentres A (C * H j) → δ * X j ^ dK ≤ (H j : ℝ) ^ dK * A.card →
      ∀ S : Set (𝓞 K → ℂ), ∀ w : ↥A → AdmissibleTests S,
      (∀ y : ↥A, ρ ≤ testCorrelation e (H j) y.val (w y).val) →
      ∃ i : ℕ, 2 ^ (k * i) ≤ H j ∧ H j < 2 ^ (k * D * (D * (i+1))) ∧
      ∃ F : 𝓞 K → ℂ, (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2 * L) (X j), F n = 0) ∧
        LocalPieces e S (H j) F ∧
        (∀ n, ‖lower (T (2^i)) F n‖ ≤ 1) ∧
        (∀ n ∉ annulus K (4 * L) (X j / ((2^i : ℕ) : ℝ)), lower (T (2^i)) F n = 0) ∧
        ρ * δ / (8 * L ^ dK) ≤ scalePairing (T (2^i)) F L (X j / ((2^i : ℕ) : ℝ))

set_option maxHeartbeats 1600000 in
theorem dyadic_gain (T : ℕ → Finset (𝓞 K))
    (hT : MitsuiLower T id atTop)
    (hloc : ∀ n, ∀ p ∈ T n, (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K)
    (hi : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n))
    (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
      (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc (3/4 * (n : ℝ)^dK) (5/4 * (n : ℝ)^dK)) :
    DyadicGain T := by
  intro e L hL H X hh hx hs ρ hr
  obtain ⟨C,hC,h⟩ := dyadic_mark_transfer e T hT hi hp hL hh hx hs hr
  refine ⟨C,hC,fun δ hd => ?_⟩
  have hl := zero_lt_one.trans hL
  obtain ⟨B,hB,hbound⟩ := annulus_harmonic_bound e (L := 4 * L) (by linarith)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hbound
  let u := ρ * δ / (8 * L ^ dK)
  have hu : 0 < u := by unfold u; positivity
  have hu' : ρ * δ / (4 * L ^ dK) = u + u := by unfold u; field_simp <;> ring
  obtain ⟨D,hD,htr⟩ := h δ hd (u/B) (div_pos hu hB)
  refine ⟨D,hD,fun k hk => ?_⟩
  obtain ⟨a,b,ha,hb,hab,hslow,hlo,hup⟩ := dyadic_indices hh hs hD hk
  have hb' : Tendsto (fun j => (2:ℕ) ^ b j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hb
  have ht := (subpower_div_dyadic hb' hslow).1
  filter_upwards [ht.eventually (eventually_ge_atTop Y),hlo,
    hx.eventually (eventually_gt_atTop 0),
    htr a b ha hb (Eventually.of_forall fun j => (hab j).symm.le) hslow] with j hYj hlo' hX hj
  intro A hA hsep hden S w hw
  obtain ⟨i,hI,F,hF,hout,hlocal,hloF,hzero,hvar,hpair⟩ := hj A hA hsep hden S w hw
  obtain ⟨hia,hib⟩ := Finset.mem_Ico.mp hI
  have hib' : i ≤ b j := hib.le.trans_eq (hab j).symm
  have hiD : i ≤ D * b j := hib'.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hpow : 2 ^ (k * i) ≤ H j := by
    refine le_trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ?_) hlo'
    rw [mul_assoc k D]
    exact Nat.mul_le_mul_left k hiD
  have hpow' : H j < 2 ^ (k * D * (D * (i+1))) :=
    (hup j).trans_le (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hia 1))))
  have hn : 0 < (2:ℕ)^i := by positivity
  refine ⟨i,hpow,hpow',F,hF,hout,?_,hloF,dyadic_lower_support T hloc hn hl F hout,?_⟩
  · intro r hr' z
    rcases hlocal r hr' z with hz|⟨y,c,hc,hy⟩
    · exact Or.inl hz
    · exact Or.inr ⟨y.val,c,w y,hc,hy⟩
  · let Z := X j / ((2^i : ℕ) : ℝ)
    have hZ : X j / ((2 ^ b j : ℕ) : ℝ) ≤ Z :=
      div_le_div_of_nonneg_left hX.le (Nat.cast_pos.mpr hn)
        (Nat.cast_le.mpr (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hib'))
    rw [dyadic_harmonic T hloc hn hl _ _ hzero, hu'] at hpair
    have he := remove_last_mark (T (2^i)) _ _ _ hB.le (div_pos hu hB).le hloF
      (hY Z (hYj.trans hZ)) (hvar Z hZ)
    rw [div_mul_cancel₀ _ hB.ne'] at he
    have hdif := (Complex.re_le_norm _).trans he
    rw [Complex.sub_re] at hdif
    change u ≤ (harmonic (annulus K (4 * L) Z)
      (fun n => (weight .liouville n : ℂ)) (lower (T (2^i)) F)).re
    change u + u ≤ (harmonic (annulus K (4 * L) Z)
      (level (T (2^i)) (orderedMass (dyadicRange T D (b j)) 1) 0) (lower (T (2^i)) F)).re at hpair
    linarith only [hpair,hdif]

end SarnakK.PrimeTransfer
