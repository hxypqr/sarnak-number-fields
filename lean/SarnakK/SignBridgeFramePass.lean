module

public import SarnakK.SignBridgeMany
public import SarnakK.SignBridgeFrame
public import SarnakK.RowSignMonotone

/-!
# Using a prepared return in the common arithmetic frame

The lower, upper and smaller windows stay in the chosen dictionary
budget. Both return maps are obtained from one pull estimate.
The original, crossed, and diagonal Gram tests use the same placement.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {Ω T F : Finset (𝓞 K)}
    {U : BallSupply K} {L L' a Y A B c M ε : ℝ} {k k' i h g H ℓ : ℕ}
    {W : Fin 4 → Set (Space Ω)} {long : ℝ → Prop}

set_option maxHeartbeats 1800000 in
def Frame.passage
    (f : Frame e S Ω T (U.T (2^i)) (U.T (2^(i-ℓ))) F k' h g (2^i*h) H L' Y B M ε W)
    (p : Prepared e S U k i h g L a Y A c ε)
    (hL : 1 < L) (ha : 1 < a) (hY : 0 < Y)
    (hw : a^3*(a^3*L) ≤ L') (hk : k+2*dK+2*dK ≤ k')
    (hA : 0 < A) (hc : 1 ≤ c) (hb : c*(c*A) ≤ B)
    (hh : 0 < h) (hH : 0 < H) (heq : 2^i*h = 2^(i-ℓ)*H)
    (hs : Supported (cutMesh e S k' L' Y H) F)
    (hl : Accepts Ω T (cutMesh e S k' L' Y H) B long) :
    Passage Ω (U.T (2^i)) (U.T (2^(i-ℓ))) T F f.active (cutMesh e S k L Y h)
      (cutMesh e S (k+2*dK+2*dK) (a^3*(a^3*L)) Y h) long A (A+c*(c*A)) ε B W := by
  have h₁ := zero_lt_one.trans hL
  have h₂ := zero_lt_one.trans (width_step hL ha)
  have h₃ := zero_lt_one.trans (width_step (width_step hL ha) ha)
  have h₄ : L ≤ a^3*L := le_mul_of_one_le_left h₁.le (one_le_pow₀ ha.le)
  have h₅ : a^3*L ≤ a^3*(a^3*L) := le_mul_of_one_le_left h₂.le (one_le_pow₀ ha.le)
  have h₆ := h₄.trans h₅
  have hbase : cutMesh e S k L Y h ⊆ cutMesh e S k' L' Y h :=
    cutMesh_mono h₁ (h₆.trans hw) hY.le (by omega)
  have hmid (n : ℕ) : cutMesh e S (k+2*dK) (a^3*L) Y n ⊆ cutMesh e S k' L' Y n :=
    cutMesh_mono h₂ (h₅.trans hw) hY.le (by omega)
  have htarget (n : ℕ) :
      cutMesh e S (k+2*dK+2*dK) (a^3*(a^3*L)) Y n ⊆ cutMesh e S k' L' Y n :=
    cutMesh_mono h₃ hw hY.le hk
  have hcp := zero_lt_one.trans_le hc
  have hg : A ≤ c*A := le_mul_of_one_le_left hA.le hc
  have hd : c*A ≤ B := (le_mul_of_one_le_left (by positivity) hc).trans hb
  refine ⟨_,_,cutMesh e S k' L' Y H,p.R,c*A,c,p.η,p.win,p.upper,p.lower,p.nonneg,hg,
    hcp.le,le_rfl,p.precision,p.small,p.budget,p.diagonal,cutMesh_mono h₁ h₆ hY.le (by omega),
    (fun X hx => f.base X (hbase hx)),(fun X hx => f.first X (hmid _ hx)),
    (fun X hx => f.second X (hmid _ hx)),f.smaller.restrict (hmid g) (Finset.Subset.refl _),hs,
    p.pull (by positivity) hh rfl,?_,p.shrink,f.original.restrict hbase (hg.trans hd),
    f.left.restrict (htarget h) hb,f.right.restrict (Set.Subset.refl _) hb,
    f.remove.mono (hmid g) (by positivity) hd,?_,p.sample⟩
  · intro q hq X hX
    exact (p.pull (by positivity) hH heq q hq X hX).mono (htarget H)
  exact fun _ hX => hl _ (hX.increase hb)

end SarnakK.WeightedDescent.Harmonic
