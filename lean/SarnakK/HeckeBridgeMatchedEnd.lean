module

public import SarnakK.HeckeBridgeMatchedInput

/-!
# The terminal estimate with controlled angular mass

The inverse cell threshold is bounded by a fixed polynomial in the
inverse bias and the inverse angular width. The thresholds required
for clipping and norm control are common to all stages.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer Amplification
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {A : BallSupply K} {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {L δ : ℝ}

set_option maxHeartbeats 2000000 in
theorem MeshSequence.terminal (q : MeshSequence A e S L δ) (b : q.Bounded)
    (hL : 1 < L) (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) (hm : A.MatchedTerminal e S) :
    ∃ D₀ : ℕ, 1 < D₀ ∧ ∀ D : ℕ, D₀ ≤ D → ∃ B : ℕ, D ≤ B ∧
    ∃ U : ℝ, ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m t : ℕ, T m ≤ t →
    ∀ h : ℕ, (∃ a : ℕ, h=2^a) → t^8 ≤ h → h ≤ (t+1)^19 → h ≤ 2^t → D^7 ≤ t →
    ∀ Y : ℝ, MatchedScale K D t Y →
    U ≤ (h:ℝ)*Y / ((2^(B*t) : ℕ) : ℝ) →
    normCeiling K (D*(B*t))^4 ≤ (h:ℝ)*Y / ((2^(B*t) : ℕ) : ℝ) →
    ∀ F ∈ cutMesh e S (meshCuts K q.p m) (3*L) Y h,
      totalPair (dyadicRange A.T D t) (dyadicRange A.T D (B*t)) 1 F < q.v m := by
  obtain ⟨M,R,U,κ,hM,hR,_,_,D₀,N,hD₀,h⟩ :=
    A.terminal_bound_bounded e (show 1 < 4*L by linarith)
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 (mesh_uniform_support e hu hL)
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((gridRadius_tendsto K).eventually (eventually_ge_atTop Y₀))
  refine ⟨D₀,hD₀,?_⟩
  intro D hD
  have hd := hD₀.trans_le hD
  obtain ⟨B,J,hB,hJ,hdata⟩ := hm L hL D hd
  let η (j : ℕ) := q.v j / 2
  have hη (j) : 0 < η j := half_pos (q.pos j)
  have hb : RealTowerBound (fun j => (η j)⁻¹) := b.bias.inv_half
  obtain ⟨d,ξ,hξ,hξ',hc⟩ := hdata M R hM hR η hη hb _ b.cuts
  choose c hc₀ hsize bound using fun j => h _ (hη j) J hJ (d j) _ (hξ j)
  have hcb : RealTowerBound (fun j => (c j)⁻¹) :=
    RealTowerBound.cell hξ hη hξ' hb hsize
  obtain ⟨C,G,hC,hG,T,hT,hterm⟩ := hc c hc₀ hcb
  refine ⟨B,hB,U,_,hT.add (TowerBound.const (N+n)),?_⟩
  intro m t ht H hpow h₁ h₂ h₃ h₄ Y hs hy hceil F hF
  change T m + (N+n) ≤ t at ht
  have hw := hterm m t (by omega) H hpow h₁ h₂ h₃ h₄ Y hs
  have hpos : 0 < H := by obtain ⟨a,rfl⟩ := hpow; positivity
  obtain ⟨hf,hout⟩ := hY₀ Y (hs.large hd.le (hn t (by omega))) _ H hpos F hF
  have hp := bound m (C m) (G m) (hC m) (hG m) D t (B*t) hD (by omega)
    (Nat.mul_le_mul_right _ hB) _ hy hceil _ hw F hF hf hout
  simpa only [η,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hp

end SarnakK.Hecke
