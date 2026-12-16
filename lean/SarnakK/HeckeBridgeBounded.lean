module

public import SarnakK.HeckeBridgeSourceRate
public import SarnakK.HeckeBridgeMatchedEndpoint

/-!
# Bounded mesh sequences for the matched double-logarithmic scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

variable {A : BallSupply K} {e : Coordinates K} {L δ : ℝ} {S : Set (𝓞 K → ℂ)}

set_option maxHeartbeats 1800000 in
theorem mesh_bounded (hm : MitsuiBalls K) (hq : QuantitativeBalls K)
    (model : CutModel e S) (apx : TowerCellCutApproximation A e S)
    (hL : 1 < L) (hδ : 0 < δ) :
    ∃ q : MeshSequence A e S L δ, q.Bounded := by
  obtain ⟨M,T,hM,hT,hstep⟩ := A.step_rates e (show 1 < 4*L by linarith)
  obtain ⟨c,hc,hsource⟩ := source_rate hm hq model apx hL
  obtain ⟨v,n,hv⟩ := jump_scale hM hT (zero_le_one.trans hc) hδ
  obtain ⟨s,hs,hball,hG,hpass⟩ := hsource hv.depth
  obtain ⟨p,hp,hcount,hbias,ht⟩ := hstep hv s hs hball hG
  have hn : (fun j => (p j).steps) = n := funext hcount
  obtain ⟨N,hN,hfit⟩ := hp.fit hball model hL (by rwa [hn])
  refine ⟨⟨s,v,p,N,hv.start,hv.pos,?_,ht,hfit⟩,hN,hp.width,hp.depth,hv.inv⟩
  intro j
  rw [hv.next,hbias]

theorem BallSupply.matched_of_rates {W : ℕ → Set (ℤ → ℂ)}
    (hm : MitsuiBalls K) (hq : QuantitativeBalls K)
    (h : ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ), sourceWaves K (W r) ⊆ S ∧
      CutModel e S ∧ TowerCellCutApproximation A e S ∧ A.MatchedTerminal e S) :
    A.MatchedData e W := by
  intro r
  obtain ⟨S,hsub,model,apx,terminal⟩ := h r
  exact ⟨S,hsub,model.unit,terminal,fun _ _ => mesh_bounded hm hq model apx⟩

end SarnakK.Hecke
