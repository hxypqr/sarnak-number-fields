module

public import SarnakK.RaisingBridgeSource

/-!
# A length jump on the clipped mesh dictionaries

The source depends only on the fixed widths and the number of returns.
The choice of how many cuts have already accumulated affects the
numerical threshold, so the same sources work along an entire chain.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1500000 in
theorem CutModel.allowed (model : CutModel e S) (apx : ShortCutApproximation e S)
    (A : BallSupply K) (hm : MitsuiBalls K)
    {L L' Lmax : ℝ} (hL : 1 < L) (h : L < L') (h' : L' < Lmax) :
    ∃ s : ℕ → JumpSource A, ∀ (p : JumpLimits) (k : ℕ), ∃ N : ℕ, ∀ {h ℓ t : ℕ} {Y : ℝ},
      (∃ a : ℕ, h = 2^a) → N ≤ ℓ → ℓ^8 ≤ h → h ≤ (ℓ+1)^19 → h ≤ 2^ℓ →
      p.width*(5*ℓ) ≤ t → gridRadius K (p.width*(5*ℓ)) ≤ Y →
      p.LayerAllowed (s p.steps) Lmax t (h*Y) (((2^ℓ*h : ℕ) : ℝ)*Y)
        (cutMesh e S k L Y h) (cutMesh e S (returnCuts K k p.steps) L' Y (2^ℓ*h)) := by
  choose s hs using model.source apx A hm hL h
  refine ⟨s,?_⟩
  intro p k
  let k' := returnCuts K k p.steps
  obtain ⟨r,hbook⟩ := cutMesh_book model (hL.trans h)
    (show 2*L' < 2*Lmax by linarith) k'
  obtain ⟨δ,hδ,N₀,hfixed⟩ := p.layer_fixed (s p.steps) e ((hL.trans h).trans h') r
  obtain ⟨h₀,hgrid⟩ := hbook hδ
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 hgrid
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀))
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.1 (hs p.steps k p.small)
  refine ⟨N₀+h₀+M+i₀+(5*p.width)^7+1,?_⟩
  intro h ℓ t Y hpow hℓ hlow hhigh hbound ht hy
  have hℓ₁ : 1 ≤ ℓ := by omega
  have hℓ' : ℓ ≤ h := (le_self_pow₀ hℓ₁ (by decide : 8 ≠ 0)).trans hlow
  have h₅ : ℓ^5 ≤ h := (pow_le_pow_right₀ hℓ₁ (by decide : 5 ≤ 8)).trans hlow
  have hle : ℓ ≤ p.width*(5*ℓ) :=
    (by omega : ℓ ≤ 5*ℓ).trans (Nat.le_mul_of_pos_left _ p.wide.le)
  have hY := hY₀ _ ((hM _ (by omega : M ≤ p.width*(5*ℓ))).trans hy)
  have hh₀ : h₀ ≤ h := by omega
  have hh₀' : h₀ ≤ 2^ℓ*h := hh₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine hfixed h ℓ t (by omega) h₅ hbound ht Y hy
    (cutMesh e S k L Y h) (cutMesh e S k' L' Y h) (cutMesh e S k' L' Y (2^ℓ*h))
    (hY _ hh₀) (hY _ hh₀') meshWords_neg ?_
  intro i hi
  obtain ⟨hscale,hli⟩ := short_at_width (by omega : (5*p.width)^7 ≤ ℓ)
    hpow hlow hhigh hbound hy hi
  exact hi₀ i (by omega) hscale hli

end SarnakK.PrimeTransfer
