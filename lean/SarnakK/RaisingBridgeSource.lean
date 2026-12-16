module

public import SarnakK.RaisingBridgeCosts
public import SarnakK.HeckeBridgeNarrow
public import SarnakK.HeckeBridgeSchedule

/-!
# A jump source selected before the accuracy and the initial cut count

The number of returns determines a sufficiently narrow annulus. The
prime supply and both cost bounds are then fixed once and for all.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Topology

theorem return_margin {L L' : ℝ} (h : L < L') (m : ℕ) :
    ∃ a : ℝ, 1 < a ∧ a ≤ 2 ∧ returnWidth L a m ≤ L' := by
  have hc : Continuous (fun a : ℝ => returnWidth L a m) := by unfold returnWidth; fun_prop
  have h₁ : returnWidth L 1 m < L' := by simpa [returnWidth] using h
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a ∧ a < 2 ∧ returnWidth L a m < L' := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds h₁))] with a h₀ h₂ h₃
    exact ⟨h₀,h₂,h₃⟩
  obtain ⟨a,ha,ha',hw⟩ := ha.exists
  exact ⟨a,ha,ha'.le,hw.le⟩

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem CutModel.source (model : CutModel e S) (apx : ShortCutApproximation e S)
    (A : BallSupply K) (hm : MitsuiBalls K)
    {L L' : ℝ} (hL : 1 < L) (h : L < L') (m : ℕ) :
    ∃ s : JumpSource A, ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      ∀ᶠ i : ℕ in atTop, ∀ {h ℓ : ℕ} {Y : ℝ}, ShortScale K i h Y → ℓ ≤ i →
      s.H.LayerPass (cutMesh e S k L Y h) (cutMesh e S (returnCuts K k m) L' Y h)
        (cutMesh e S (returnCuts K k m) L' Y (2^ℓ*h)) i ℓ m s.c s.G ε := by
  obtain ⟨a,ha,ha₂,hw⟩ := return_margin h m
  obtain ⟨H,hH,hn⟩ := A.narrow hm ha
  obtain ⟨c,G,hc,hG,hs⟩ := model.layers apx H hL ha ha₂ hn m hw
  exact ⟨⟨H,hH,c,G,zero_le_one.trans hc,hG⟩,hs⟩

theorem short_at_width {w i h ℓ : ℕ} {Y : ℝ}
    (hℓ : (5*w)^7 ≤ ℓ) (hpow : ∃ a : ℕ, h = 2^a)
    (h₁ : ℓ^8 ≤ h) (h₂ : h ≤ (ℓ+1)^19) (h₃ : h ≤ 2^ℓ)
    (hy : gridRadius K (w*(5*ℓ)) ≤ Y) (hi : i ∈ Finset.Ico (5*ℓ) (w*(5*ℓ))) :
    ShortScale K i h Y ∧ ℓ ≤ i := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  have hli : ℓ ≤ i := by omega
  refine ⟨⟨hpow,?_,h₂.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hli) _),
    h₃.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hli),
    (gridRadius_mono K hu.le).trans hy⟩,hli⟩
  calc
    _ ≤ (w*(5*ℓ))^7 := Nat.pow_le_pow_left hu _
    _ = (5*w)^7 * ℓ^7 := by rw [← mul_pow]; ring
    _ ≤ ℓ * ℓ^7 := Nat.mul_le_mul_right _ hℓ
    _ = ℓ^8 := (pow_succ' ℓ 7).symm
    _ ≤ _ := h₁

end SarnakK.PrimeTransfer
