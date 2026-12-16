module

public import SarnakK.RaisingBridgeAddresses
public import SarnakK.RaisingBridgeMeshWords
public import SarnakK.RaisingBridgeGridWindow

/-!
# Patching constant row multipliers

A bounded scalar can be chosen independently on each block with no
additional cost. For harmonic sign tests the scalar is the reciprocal
norm at the base of the block multiplied by the global volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {N : ℕ} {L Y C δ a : ℝ}
    (G : AnnulusGrid e L Y N C δ)
    {U : Set (↥(cube e N) → ℂ)} {X : 𝓞 K → ℂ}

include G in
theorem patch_cost (ha : 0 < a)
    (hs : ∀ n, X n ≠ 0 → ∃ y : GridSet K L Y, ∃ v : ↥(cube e N),
      (N : 𝓞 K)*y.val + v.val = n)
    (hc : ∀ y : GridSet K L Y, WaveCost U a
      (fun v : ↥(cube e N) => X ((N : 𝓞 K)*y.val+v.val))) :
    WaveCost (meshWords e L Y N U) a X := by
  have hp := G.toGrid.patch (U := fun _ => U) (Set.Subset.refl _) ha (G.toGrid.read X) hc
  rw [G.toGrid.write_read hs] at hp
  rwa [← G.words_eq]

include G in
theorem patch_multiplier (ha : 0 < a) (hX : X ∈ meshWords e L Y N U)
    {β : 𝓞 K → ℝ} (hb : ∀ y : GridSet K L Y, ∃ b : ℝ, |b| ≤ a ∧
      ∀ v : ↥(cube e N), β ((N : 𝓞 K)*y.val+v.val) = b) :
    WaveCost (meshWords e L Y N U) a (fun n => β n • X n) := by
  refine patch_cost G ha (fun n hn => hX.1 n (fun hz => hn (by simp [hz]))) ?_
  intro y
  obtain ⟨b,hb',he⟩ := hb y
  have hc := (hX.2 y.val).cost.scale b
  rw [mul_one] at hc
  simpa only [Pi.smul_def,he] using hc.increase hb'

def freezer (e : Coordinates K) (N : ℕ) (Y : ℝ) (n : 𝓞 K) : ℝ :=
  (N*Y)^dK * (OrdinaryLaw.mass ((N : 𝓞 K)*OrdinaryLaw.address e N n))⁻¹

theorem freezer_at (hh : 0 < N) (y : GridSet K L Y) (v : ↥(cube e N)) :
    freezer e N Y ((N : 𝓞 K)*y.val+v.val) =
      (N*Y)^dK * (OrdinaryLaw.mass ((N : 𝓞 K)*y.val))⁻¹ := by
  rw [freezer,← nsmul_eq_mul N y.val,cube_address e hh y v,nsmul_eq_mul]

include G in
theorem freezer_cost (hl : 0 < L) (hX : X ∈ meshWords e L Y N U) :
    WaveCost (meshWords e L Y N U) ((2*L)^dK) (fun n => freezer e N Y n • X n) := by
  refine patch_multiplier G (by positivity) hX ?_
  intro y
  refine ⟨_,?_,freezer_at G.side y⟩
  have hY := G.large
  have hn := G.side
  have hm : OrdinaryLaw.mass (N : 𝓞 K) = (N : ℝ)^dK := by
    rw [OrdinaryLaw.mass,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,Nat.cast_pow]
  rw [OrdinaryLaw.mass_mul,hm,abs_of_nonneg (by unfold OrdinaryLaw.mass; positivity)]
  calc
    _ = Y^dK * gridWeight y := by unfold gridWeight; rw [mul_pow,mul_inv]; field_simp
    _ ≤ _ := by
      have ht := (gridWeight_bounds hl hY y).2
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < Y^dK)).mp ht

include G in
theorem freezer_error {ρ : ℝ} (hd : δ ≤ 1/2) (hr : 2*δ ≤ ρ)
    (y : GridSet K L Y) (v : ↥(cube e N)) :
    let n := (N : 𝓞 K)*y.val+v.val
    |(OrdinaryLaw.mass n)⁻¹ - freezer e N Y n / (N*Y)^dK| ≤ ρ / OrdinaryLaw.mass n := by
  dsimp only
  have hY := G.large
  have hn := G.side
  rw [freezer_at hn y v,mul_div_cancel_left₀ _ (by positivity),div_eq_mul_inv]
  have hh := G.variation y v
  have hm := show (0:ℝ) ≤ (OrdinaryLaw.mass ((N : 𝓞 K)*y.val))⁻¹ by
    unfold OrdinaryLaw.mass; positivity
  have hx : (OrdinaryLaw.mass ((N : 𝓞 K)*y.val))⁻¹ ≤
      2 * (OrdinaryLaw.mass ((N : 𝓞 K)*y.val+v.val))⁻¹ := by
    linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_right hd hm]
  refine hh.trans ((mul_le_mul_of_nonneg_left hx G.error).trans ?_)
  rw [← mul_assoc,mul_comm δ]
  exact mul_le_mul_of_nonneg_right hr (by unfold OrdinaryLaw.mass; positivity)

end SarnakK.WeightedDescent.Harmonic
