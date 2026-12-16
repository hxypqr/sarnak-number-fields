module

public import SarnakK.SignBridgeAccept
public import SarnakK.SignBridgeFrame
public import SarnakK.SignBridgeGrowth

/-!
# A uniform score for the longer return

The observation side is the dyadic ratio of the paired prime bands.
Its displacement under a top prime fits the padded larger mesh.
The freezing accuracy is chosen using only the common mass and cost.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {B L M ε : ℝ}

theorem top_clock {P : ℕ} (hp : 0 < P) :
    Tendsto (fun X : ℝ => (P:ℝ)*X / paddedSide P) atTop atTop := by
  have hh := hp.trans_le (paddedSide_ge P)
  exact (tendsto_id.const_mul_atTop (by positivity : (0:ℝ) < P)).atTop_div_const
    (by positivity : (0:ℝ) < paddedSide P)

theorem clock_eq {P : ℕ} (hp : 0 < P) (X : ℝ) :
    (paddedSide P:ℝ) * ((P:ℝ)*X / paddedSide P) = P*X :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (hp.trans_le (paddedSide_ge P))).ne'

theorem long_clock_eq {P : ℕ} (hp : 0 < P) (X : ℝ) :
    ((2^bandIndex P*paddedSide P:ℕ):ℝ) * ((P:ℝ)*X / paddedSide P) =
      P*(2^bandIndex P*X) := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,clock_eq hp,mul_left_comm]

theorem long_side :
    Tendsto (fun P : ℕ => (2:ℕ)^bandIndex P) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp bandIndex_large

set_option maxHeartbeats 1100000 in
theorem height_accepts (model : CutModel e S) (Q : BallSupply K)
    (hL : 1 < L) (hB : 0 < B) (hM : 0 < M) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : ℕ}, 0 < P → ∀ᶠ X : ℝ in atTop,
      let h := paddedSide P
      let H := 2^bandIndex P*h
      let Y := (P:ℝ)*X/h
      ∀ {Ω F : Finset (𝓞 K)} {k : ℕ}, WindowFamily e S Ω (Q.T P) F k h H L Y M →
        Accepts Ω (Q.T P) (cutMesh e S k L Y H) B
          (LongScore e (clipped S (k+2*dK)) (Q.T P) P (2^bandIndex P)
            (P*(2^bandIndex P*X)) (2*L) c ε) := by
  obtain ⟨D,hD,hd⟩ := sliding_diameter e
  obtain ⟨C,_,hg⟩ := annulus_grid e hL
  have hl := zero_lt_one.trans hL
  let δ := min (1/2) (ε/(4*M*B))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' := (le_div_iff₀ (by positivity : 0 < 4*M*B)).mp
    (show δ ≤ ε/(4*M*B) from min_le_right _ _)
  refine ⟨slidingCost e D L * B,by unfold slidingCost; positivity,?_⟩
  intro P hp
  let h := paddedSide P
  let H := 2^bandIndex P*h
  have hh : 0 < h := hp.trans_le (paddedSide_ge P)
  have hH : 0 < H := Nat.mul_pos (by positivity) hh
  have hh' : P*2^bandIndex P ≤ H := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (paddedSide_ge P)
  filter_upwards [(top_clock hp).eventually (hg δ hδ),
    (top_clock hp).eventually (grid_sites_inside e hL)] with X hG hs
  dsimp only
  intro Ω F k w
  have hv := (volume_mono (Q.T P) w.longSites).trans w.cost
  rw [← long_clock_eq hp X]
  refine accepts_cut (hG H hH) model hl hD.le (hd hp hh' Q) (hs H hH)
    (w.longSites.trans w.contained) hB.le (min_le_left _ _) le_rfl ?_ le_rfl
  exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans (by linarith only [hδ'])

end SarnakK.WeightedDescent.Harmonic
