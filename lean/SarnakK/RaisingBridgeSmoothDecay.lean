module

public import SarnakK.RaisingBridgeMarkRoom
public import SarnakK.RaisingBridgeSmoothError
public import SarnakK.RaisingBridgeMarked
public import SarnakK.RaisingBridgeShell

/-!
# Smooth marked estimates suffice for a regular ball

The bump is chosen only after fixing the required accuracy. Its
inner radius is fixed before the prime index. The lower exponent
for the second family is independent of this choice.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke
local notation "V" => mixedEmbedding.mixedSpace K

def SmoothMarkedDecay (A : BallSupply K) (e : Coordinates K) (S : Set (𝓞 K → ℂ)) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 1 < b ∧ ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ k : ℕ, ∀ L ε : ℝ, 1 < L → 0 < ε →
    ∀ w : ContDiffBump (1 : V), w.rOut < A.r →
    ∀ᶠ X : ℝ in atTop, ∀ i u H : ℕ, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
        SlideBound e S k (level P (smoothMark A w u) J) L X H ε

variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)}
    {P : Finset (𝓞 K)} {i u H J k : ℕ} {X L δ ε M : ℝ}

theorem substantial_nonempty
    (hm : 1 ≤ (Real.log (Real.log X))^5 * realMass P) : P.Nonempty := by
  by_contra hn
  norm_num [Finset.not_nonempty_iff_eq_empty.mp hn,realMass] at hm

theorem smooth_slide (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1)
    (hL : 0 < L) (hX : 0 < X) (hd : 0 ≤ δ) (hi : i < u)
    (hp : P ⊆ A.T (2^i)) (hm : 1 ≤ (Real.log (Real.log X))^5 * realMass P)
    {w : ContDiffBump (1 : V)}
    (hs : 0 < smoothMass A w u)
    (hr : realMass (A.T (2^u)) - smoothMass A w u ≤ δ * realMass (A.T (2^u)))
    (hgeom : ∀ z ∈ annulus K L X, ∀ v ∈ cube e H, z+v ∈ annulus K (2*L) X)
    (hbot : harmonicMoment (annulus K (4*(2^J*L))
        (X/((2^i : ℕ) : ℝ)^J/((2^u : ℕ) : ℝ))) (fun _ => 1) ≤ M)
    (hδ : 2*δ*M*(2*L)^dK ≤ ε/2)
    (hg : SlideBound e S k (level P (smoothMark A w u) J) L X H (ε/2)) :
    SlideBound e S k (level P (orderedMass (A.T (2^u)) 1) J) L X H ε := by
  have ht := (smooth_error_harmonic (X := X) hL hp (substantial_nonempty hm) hi J hs hr).trans
    (mul_le_mul_of_nonneg_left hbot (by positivity))
  exact (hg.perturb hu hL hX hgeom ht).increase hX.le (by linarith only [hδ])

set_option maxHeartbeats 1050000 in
theorem SmoothMarkedDecay.full (h : SmoothMarkedDecay A e S) (ha : RegularLogBall A)
    (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) : MarkedDecay A e S := by
  intro a h₀
  obtain ⟨b,hb,hmark⟩ := h a h₀
  refine ⟨b,hb,?_⟩
  intro B hB J hJ k L ε hL he
  have hl := zero_lt_one.trans hL
  obtain ⟨M,hM,hroom⟩ := mark_room e hL B J
  let δ := (ε/2)/(2*M*(2*L)^dK)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨w,hw,hh⟩ := ha.smooth hd
  obtain ⟨U,hU⟩ := eventually_atTop.1 hh
  filter_upwards [hroom,hmark B hB J hJ k L _ hL (half_pos he) w hw,
    eventually_ge_atTop (((2^(2^(U+1):ℕ) : ℕ) : ℝ))] with X hx hg hx'
  intro i u H hwin hradius P hp hm
  obtain ⟨hs,hr⟩ := hU u (hwin.large_index hb hx')
  obtain ⟨hgeom,hbot⟩ := hx.2.2 hwin
  refine smooth_slide hu hl hx.1 hd.le (hwin.separated hb hx.2.1) hp hm hs hr
    hgeom hbot ?_ (hg i u H hwin hradius P hp hm)
  exact le_of_eq (by unfold δ; field_simp)

end SarnakK.PrimeTransfer
