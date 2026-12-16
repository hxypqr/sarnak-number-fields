module

public import SarnakK.HeckeBridgeLayers
public import SarnakK.HeckeBridgeTerminal

/-!
# The obstruction at the initial length

The number of transitions may vary between samples. The late marks
stay fixed along a string. The first dictionary may contain any
one-bounded tests permitted by the model, including a packed test.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "Test" => (𝓞 K → ℂ)

def BallSupply.LayerChainModels (s : ℕ → ℝ → ℕ → JumpSource A)
    (v : ℕ → ℝ) (p : ℕ → JumpLimits) (m : ℕ) (L Y : ℝ)
    {M R : ℝ} {J : ℕ} (d : Parameters J (2*(M+1)) R (v m / 2))
    (ξ c C G : ℝ) (D t u : ℕ) (X : ℕ → ℝ) (B : ℕ → Set Test) : Prop :=
  (∀ k < m, (p k).LayerAllowed (s k (v k) (p k).steps) L t (X k) (X (k+1)) (B k) (B (k+1))) ∧
    Y ≤ X 0 / ((2^u : ℕ) : ℝ) ∧ normCeiling K (D*u)^4 ≤ X 0 / ((2^u : ℕ) : ℝ) ∧
    (∀ F ∈ B m, (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2*L) (X m), F n = 0)) ∧
    A.TerminalWaves d ξ c C G L (X m) D t u (B m)

set_option maxHeartbeats 1400000 in
theorem BallSupply.layer_chain_bound (e : Coordinates K) {L δ : ℝ}
    (hL : 1 < L) (hδ : 0 < δ) (s : ℕ → ℝ → ℕ → JumpSource A) :
    ∃ v : ℕ → ℝ, ∃ p : ℕ → JumpLimits, v 0 = δ ∧ (∀ k, 0 < v k) ∧
      (∀ k, v (k+1) = min (v k / 2) (p k).bias) ∧
    ∃ M R Y : ℝ, 0 < M ∧ 0 < R ∧ 0 < Y ∧ ∃ D₀ N : ℕ, 1 < D₀ ∧
    ∀ m J : ℕ, 2 ≤ J → ∀ d : Parameters J (2 * (M+1)) R (v m / 2),
    ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 < c ∧ ∀ C G : ℝ, 0 ≤ C → 0 ≤ G →
    ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → D*t ≤ u →
    ∀ X : ℕ → ℝ, ∀ B : ℕ → Set Test,
      A.LayerChainModels s v p m L Y d ξ c C G D t u X B →
      ∀ F ∈ B 0, totalPair (dyadicRange A.T D t) (dyadicRange A.T D u) 1 F < δ := by
  obtain ⟨v,p,hv₀,hv,hn,hchain⟩ := A.layer_chain e hL hδ s
  obtain ⟨M,R,Y,hM,hR,hY,D₁,N₁,hD₁,hend⟩ := A.terminal_bound e hL
  obtain ⟨D₂,N₂,_,hlate⟩ := A.late_ranges
  refine ⟨v,p,hv₀,hv,hn,M,R,Y,hM,hR,hY,max D₁ D₂,max N₁ N₂,hD₁.trans_le (le_max_left _ _),?_⟩
  intro m J hJ d ξ hξ
  obtain ⟨c,hc,h⟩ := hend _ (half_pos (hv m)) J hJ d ξ hξ
  refine ⟨c,hc,?_⟩
  intro C G hC hG D t u hD ht hu X B hm F hF
  obtain ⟨hstep,hX,hceil,hunit,hmodel⟩ := hm
  by_contra! hlarge
  have hl := hlate D t u ((le_max_right _ _).trans hD) ((le_max_right _ _).trans ht) hu
  obtain ⟨hx,W,hW,hpair⟩ := hchain D t u hl X B hceil m hstep F hF hlarge
  have hle := div_le_div_of_nonneg_right hx (by positivity : 0 ≤ ((2^u : ℕ) : ℝ))
  obtain ⟨hW',hout⟩ := hunit W hW
  have hsmall := h C G hC hG D t u ((le_max_left _ _).trans hD) ((le_max_left _ _).trans ht) hu
    (X m) (hX.trans hle) (hceil.trans hle) (B m) hmodel W hW hW' hout
  exact hsmall.not_ge ((show 2 * (v m / 2) = v m by ring).le.trans hpair)

def BallSupply.ChainModels (s : ℕ → ℝ → JumpSource A)
    (v : ℕ → ℝ) (p : ℕ → JumpLimits) (m : ℕ) (L Y : ℝ)
    {M R : ℝ} {J : ℕ} (d : Parameters J (2*(M+1)) R (v m / 2))
    (ξ c C G : ℝ) (D t u : ℕ) (X : ℕ → ℝ) (B : ℕ → Set Test) : Prop :=
  (∀ k < m, (p k).Allowed (s k (v k)) L t (X k) (X (k+1)) (B k) (B (k+1))) ∧
    Y ≤ X 0 / ((2^u : ℕ) : ℝ) ∧ normCeiling K (D*u)^4 ≤ X 0 / ((2^u : ℕ) : ℝ) ∧
    (∀ F ∈ B m, (∀ n, ‖F n‖ ≤ 1) ∧ (∀ n ∉ annulus K (2*L) (X m), F n = 0)) ∧
    A.TerminalWaves d ξ c C G L (X m) D t u (B m)

set_option maxHeartbeats 1400000 in
theorem BallSupply.chain_bound (e : Coordinates K) {L δ : ℝ}
    (hL : 1 < L) (hδ : 0 < δ) (s : ℕ → ℝ → JumpSource A) :
    ∃ v : ℕ → ℝ, ∃ p : ℕ → JumpLimits, v 0 = δ ∧ (∀ k, 0 < v k) ∧
      (∀ k, v (k+1) = min (v k / 2) (p k).bias) ∧
    ∃ M R Y : ℝ, 0 < M ∧ 0 < R ∧ 0 < Y ∧ ∃ D₀ N : ℕ, 1 < D₀ ∧
    ∀ m J : ℕ, 2 ≤ J → ∀ d : Parameters J (2 * (M+1)) R (v m / 2),
    ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 < c ∧ ∀ C G : ℝ, 0 ≤ C → 0 ≤ G →
    ∀ D t u : ℕ, D₀ ≤ D → N ≤ t → D*t ≤ u →
    ∀ X : ℕ → ℝ, ∀ B : ℕ → Set Test,
      A.ChainModels s v p m L Y d ξ c C G D t u X B →
      ∀ F ∈ B 0, totalPair (dyadicRange A.T D t) (dyadicRange A.T D u) 1 F < δ := by
  obtain ⟨v,p,hv₀,hv,hn,M,R,Y,hM,hR,hY,D₀,N,hD,h⟩ :=
    A.layer_chain_bound e hL hδ (fun k x _ => s k x)
  refine ⟨v,p,hv₀,hv,hn,M,R,Y,hM,hR,hY,D₀,N,hD,?_⟩
  intro m J hJ d ξ hξ
  obtain ⟨c,hc,ht⟩ := h m J hJ d ξ hξ
  refine ⟨c,hc,?_⟩
  intro C G hC hG D t u hD' ht' hu X B hm
  obtain ⟨hstep,hX,hceil,hunit,hmodel⟩ := hm
  exact ht C G hC hG D t u hD' ht' hu X B
    ⟨fun k hk => (hstep k hk).layer,hX,hceil,hunit,hmodel⟩

end SarnakK.Hecke
