module

public import SarnakK.CharBridgeSplit
public import SarnakK.CharBridgeWindow

/-! # The pole-cleared conductor condition on the low spectrum -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

/-- A uniform conductor bound for low characters of the mixed unit group.
The family consists of the actual Hecke twists in the Mellin estimate. -/
def LowConductor (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ∃ m : ℕ, 2 ≤ m ∧ ∀ᶠ X : ℝ in atTop,
      ∀ i : ℕ, (8:ℝ) ≤ 2^i → (2:ℝ)^i ≤ Real.log X →
      ∀ d : ℕ, 0 < d → d ≤ 2^i →
      ∀ σ : ↥(normOne K) →ₜ* Circle, ∀ t : ℝ,
        NearChar (polarChar σ t) (8/2^i) (1/4) → LowGrowth d σ L C ((Real.log X)^m)

theorem marked_signed_decay (h : Hypothesis K) (hc : LowConductor K)
    {L : ℝ} (hL : 0 < L) (c : LowerCutoff K L) (B J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X →
      (8:ℝ) ≤ 2^i → (2:ℝ)^i ≤ Real.log X →
      ∀ A : BallSupply K, ∀ P ⊆ A.T (2^i), P.Nonempty →
      SignedDecay P J c i (X/((2^u:ℕ):ℝ)) (X^(-(dK:ℝ)/64)) := by
  obtain ⟨C,hC,hc'⟩ := hc
  obtain ⟨N,hN,hl⟩ := marked_second_low h c.W c.compact c.smooth
    (by positivity : 0 < (2*L)⁻¹ ^ dK) (c.range_norm hL) hC
  obtain ⟨m,hm,hg⟩ := hc' N hN
  filter_upwards [hl B J m hm,hg] with X hx hX
  intro a b i u H hw hi hi' A P hp hn d hd hd' η F hF σ t ht
  have he := near_radial ht (by positivity) ((div_le_one (by positivity)).mpr hi) (by norm_num)
  rw [show (8:ℝ)/(8/2^i) = 2^i by field_simp] at he
  push_cast
  exact hx hw A P hp hn hd hd' η F hF σ (hX i hi hi' d hd hd' σ t ht) t he

end SarnakK.PrimeTransfer
