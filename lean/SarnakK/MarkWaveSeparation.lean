module

public import SarnakK.MarkWaveMixture

/-!
# The separating family has bounded length

The number of summands depends only on the witness gap and is therefore
independent of the number of sites and the size of the dictionary.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

def steps (τ : ℝ) := ⌈8/τ^2⌉₊ + 1

theorem steps_pos (τ : ℝ) : 0 < steps τ := Nat.succ_pos _

theorem steps_upper (τ : ℝ) : (steps τ:ℝ) ≤ 8/τ^2 + 2 := by
  rw [steps,Nat.cast_add,Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8/τ^2)]

theorem steps_gain {τ : ℝ} (ht : 0 < τ) : 2/τ < steps τ * (τ/4) := by
  have h : 8/τ^2 < (steps τ : ℝ) := by
    rw [steps,Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  rw [div_lt_iff₀ ht]
  linarith only [(div_lt_iff₀ (by positivity : 0 < τ^2)).mp h]

variable {V : Type} [Fintype V] [Nonempty V] {B W : Set (V → ℂ)}
    {C : V → ℂ} {τ t : ℝ}

theorem Separates.mixture (h : Separates B W C τ) (ht : 0 < τ)
    (hu : ∀ b ∈ B, unit b) :
    ∃ w : Fin (steps τ) → V → ℂ, (∀ i, w i ∈ W ∧ unit (w i)) ∧
      ∀ b, WaveCost B 1 b →
        score b (∑ i, w i) + steps τ * (τ/4) * Fintype.card V < score C (∑ i, w i) := by
  obtain ⟨w,hw,hgap⟩ := h.rounds ht (steps τ)
  refine ⟨w,hw,fun b hb => ?_⟩
  have h₁ := hgap b hb
  rw [potential,score_sub] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (energy_le (hb.unit_bound hu))
    (by positivity : 0 ≤ 2/τ)
  have h₃ := mul_lt_mul_of_pos_right (steps_gain ht)
    (by positivity : 0 < (Fintype.card V:ℝ))
  linarith only [h₁,h₂,h₃]

/-- A bounded witness for every residual larger than the target error. -/
def Detect (B W : Set (V → ℂ)) (C : V → ℂ) (t τ : ℝ) : Prop :=
  ∀ a, WaveCost B 1 a → t * Fintype.card V < energy (a-C) →
    ∃ w ∈ W, unit w ∧ τ * Fintype.card V ≤ score (C-a) w

theorem Detect.fit (h : Detect B W C t τ) (ht : 0 < τ)
    (hu : ∀ b ∈ B, unit b)
    (hc : ∀ w : Fin (steps τ) → V → ℂ, (∀ i, w i ∈ W ∧ unit (w i)) →
      ∃ b, WaveCost B 1 b ∧
        score C (∑ i, w i) ≤ score b (∑ i, w i) + steps τ * (τ/4) * Fintype.card V) :
    ∃ b, WaveCost B 1 b ∧ energy (b-C) ≤ t * Fintype.card V := by
  by_contra! hn
  have hs : Separates B W C τ := fun a ha => h a ha (hn a ha)
  obtain ⟨w,hw,he⟩ := hs.mixture ht hu
  obtain ⟨b,hb,hb'⟩ := hc w hw
  exact (he b hb).not_ge hb'

end SarnakK.PrimeTransfer.MarkWave
