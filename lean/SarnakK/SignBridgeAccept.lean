module

public import SarnakK.SignBridgeSliding
public import SarnakK.SignBridgeVolume

/-!
# Cancellation test on the larger level

When the displacement of the top primes at side h fits a fixed
enlargement of one tile, every raised word at side N is read by
one common longer score.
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
    {k h N P : ℕ} {L Y C δ M R a b ε ρ : ℝ}
    {Ω T : Finset (𝓞 K)}

theorem mesh_window (G : AnnulusGrid e L Y N C δ) {U : Set (↥(cube e N) → ℂ)}
    (hr : (1+δ) * gridScale K L Y ≤ R^2) (hu : ∀ w ∈ U, ∀ v, ‖w v‖ ≤ 1) :
    Nonempty (AtomWindow (meshWords e L Y N U) R) := by
  let _ : Nonempty ↥(cube e N) := ⟨⟨position e N 0,tile_position e G.side 0⟩⟩
  rw [← G.words_eq]
  exact G.toGrid.window G.prob_pos G.prob_sum hr hu

theorem mesh_sites {U : Set (↥(cube e N) → ℂ)}
    (W : AtomWindow (meshWords e L Y N U) R) {n : 𝓞 K} (hn : n ∈ W.sites) :
    ∃ y : GridSet K L Y, ∃ v : ↥(cube e N), (N : 𝓞 K)*y.val+v.val = n := by
  obtain ⟨X,hX,hne⟩ := (W.active _).mp hn
  exact hX.1 n hne

set_option maxHeartbeats 900000 in
theorem accepts_cut (G : AnnulusGrid e L Y N C δ)
    (model : CutModel e S) (hl : 0 < L) (hM : 0 ≤ M)
    (hd : ∀ p ∈ T, ∀ v : ↥(cube e h), p*v.val ∈ centredBox e (M*N))
    (hs : ∀ y : GridSet K L Y, ∀ v : ↥(cube e N),
      (N : 𝓞 K)*y.val + v.val ∈ annulus K (4*L) (N*Y))
    (hw : annulus K (4*L) (N*Y) ⊆ Ω)
    (ha : 0 ≤ a) (hδ : δ ≤ 1/2) (hr : 2*δ ≤ ρ)
    (he : volume T (annulus K (4*L) (N*Y)) * (a*ρ) ≤ ε/2)
    (hb : slidingCost e M L * a ≤ b) :
    Accepts Ω T (cutMesh e S k L Y N) a
      (LongScore e (clipped S (k+2*dK)) T P h (N*Y) (2*L) b ε) := by
  let R' := Real.sqrt ((1+δ)*gridScale K L Y)
  have hR : (1+δ)*gridScale K L Y ≤ R'^2 := by
    have hh := G.scale_pos
    have hi := G.error
    exact (Real.sq_sqrt (by positivity)).symm.le
  obtain ⟨W⟩ := mesh_window G hR (cutWords_unit model.unit (k := k))
  have hsub : W.sites ⊆ annulus K (4*L) (N*Y) := by
    intro n hn
    obtain ⟨y,v,rfl⟩ := mesh_sites W hn
    exact hs y v
  have hρ : 0 ≤ ρ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) G.error).trans hr
  refine accepts_of_frozen e _ (β := freezer e N Y) W (hsub.trans hw) ?_ ?_
    ((mul_le_mul_of_nonneg_right (volume_mono T hsub) (by positivity)).trans he)
    (by unfold slidingCost; positivity) hb ?_
  · rwa [show 2*(2*L) = 4*L by ring]
  · intro n hn
    obtain ⟨y,v,rfl⟩ := mesh_sites W hn
    exact freezer_error G hδ hr y v
  intro X hX p hp y _
  exact frozen_row G model hl hM p y (hd p hp) hX

end SarnakK.WeightedDescent.Harmonic
