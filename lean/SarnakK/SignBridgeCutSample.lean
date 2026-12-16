module

public import SarnakK.SignBridgeLate
public import SarnakK.RaisingBridgeCutLift

/-!
# Raising samples for the clipped mesh dictionaries

All non-geometric hypotheses are stated on individual cubes.
The log of the word length can have quadratic rather than linear
growth in the index of the auxiliary prime band.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1300000 in
theorem cut_samples (model : CutModel e S) (H : BallSupply K)
    {L a : ℝ} (hL : 1 < L) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hn : ∀ n, H.T n ⊆ annulus K a n) :
    ∃ c R₀ : ℝ, 1 ≤ c ∧ 0 < R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R → ∀ (k l : ℕ) {A W ε B : ℝ},
    0 < A → c*A ≤ W → 0 < ε → 0 ≤ B →
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i : ℕ in atTop, ∀ j ≥ i, ((j:ℝ)+1)^7 ≤ ((2^i : ℕ):ℝ) →
      ∀ {h : ℕ} {Y : ℝ},
      (∃ m : ℕ, h = 2^m) → ((j:ℝ)+1)^7 ≤ h → Real.log h ≤ B*((j:ℝ)+1) →
      gridRadius K i ≤ Y →
      CutApproximation e S (k+2*dK) l (H.T (2^i)) (2^i*h) t →
      ∀ Z : AtomWindow (cutMesh e S l (a^3*L) Y (2^i*h)) R,
      ∀ X : 𝓞 K → ℂ, WaveCost (cutMesh e S k L Y h) A X →
      HasSample (H.T (2^i)) (cutMesh e S k L Y h) Z X A W ε := by
  obtain ⟨J,hJ,hband⟩ := dyadic_band H hn
  obtain ⟨c,R,hc,hR,hlift⟩ := late_samples e hL ha ha₂
  refine ⟨c,R,hc,hR,?_⟩
  intro R' hR' k l A W ε B hA hW he hB
  obtain ⟨ρ,t,hρ,ht,hstep⟩ := hlift hR' hA hW he
  obtain ⟨r,hr⟩ := model.cover k
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr hρ)
  refine ⟨t,ht,?_⟩
  filter_upwards [hband,hstep r hJ.le hB,gridRadius_power K (2*dK+1),eventually_ge_atTop m]
    with i hb hs hy hi
  intro j hij hj h Y hpow hh hlog hY hapx Z X hX
  have hh' : 0 < h := by obtain ⟨q,rfl⟩ := hpow; positivity
  have him : (j:ℝ)+1 ≤ h := (le_self_pow₀
    (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by decide : 7 ≠ 0)).trans hh
  have hmh : m ≤ h := (hi.trans hij).trans (Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans him))
  exact hs j hij hj hh' hh hlog (hy.trans hY) (hb hpow hY)
    (cutWords e S k h) (cutWords e S l (2^i*h)) (hm h hmh)
    (cutWords_unit model.unit) model.cut_active
    (fun M _ => hapx.rows model.affine hh' M) Z X hX

end SarnakK.WeightedDescent.Harmonic
