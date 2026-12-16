module

public import SarnakK.PhaseKPrepared
public import SarnakK.PhaseKCriterion

/-!
# Fixing the complete schedule of lift losses before the horizontal cutoff
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open SimLift MarkGraph OrdinaryLaw Filter Malcev
local notation "V" => mixedEmbedding.mixedSpace K



def PreparedReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ cost : LiftRequest → LiftBudget, ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∃ T₀ : ArchPeriod K, (2*L*4)^2 < Real.exp T₀.step ∧
    ∀ R C M₀ α γ d : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ → 0 < d →
    0 < C → SlideGeometry e R N →
    ∃ (κ : Type) (_ : Fintype κ) (requests : κ → LiftRequest),
    ∃ w₀ : ℕ, ∀ W ≥ w₀,
    ∃ n M T : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        GoodPhase requests (cost ∘ requests) M T T₀ e A P L X β c R C M₀ α γ d J i u H r s D t q N B W

set_option maxHeartbeats 2200000 in
theorem PreparedReduction.selected {A : BallSupply K} {e : Coordinates K} {a b : ℕ}
    (ha : 0 < a) (hb : 100000000 ≤ b) (h : PreparedReduction A e a b) :
    SelectedPacketReduction A e a b := by
  obtain ⟨cost,hsupply⟩ := prepare_all e hb
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,T₀,hT₀,hs⟩ := h cost B hB J hJ L β c hL hβ hc r s
  refine ⟨t,q,ht,hq,T₀,hT₀,?_⟩
  intro R C M₀ α γ d N hM₀ hα hγ hd
  by_cases hroom : 0 < C ∧ SlideGeometry e R N
  case neg =>
    refine ⟨dK+1,1,1,0,le_rfl,one_pos,one_pos,Eventually.of_forall ?_⟩
    intro X i u H w grid P hp hmass D hi hpow hf
    obtain ⟨p,𝓜,_,_,ι,_,x,I,k,_,_,ψ,F,g,_,_,_,_,j,_,_,l,_,_,_,_,_,hC,hN,_⟩ := hf
    exact (hroom ⟨hC,hN⟩).elim
  obtain ⟨κ,inst,requests,hr⟩ := hs R C M₀ α γ d N hM₀ hα hγ hd hroom.1 hroom.2
  have hN : 0 < N := Nat.cast_pos.mp (lt_trans (mul_pos (by norm_num) hroom.2.pos) hroom.2.gap)
  obtain ⟨n₀,w₁,hl⟩ := prepared_lifts A e a b B J (2*L) β R C M₀ α γ N
    (by linarith) hroom.2.pos hroom.1 hM₀ hα hγ hN hsupply requests
  obtain ⟨w₀,hr'⟩ := hr
  let W := dK+1+w₀+w₁
  obtain ⟨n,M,T,hw⟩ := hr' W (by unfold W; omega)
  let n' := n₀+n+1
  refine ⟨W,n',(M+2)*2,T+1,by unfold W; omega,by unfold n'; omega,by omega,?_⟩
  filter_upwards [hl,hw,logarithmic_witness e ha (by omega : 1 < b) B J hL hβ,
    eventually_gt_atTop (0:ℝ)] with X hy hx hlog hX
  intro i u H w grid P hp hmass D hi hpow hf
  obtain ⟨p,𝓜,hrank,hsize,ι,hι,x,I,k,hk,hcut,ψ,F,g,hψ,hF,hg,hno,
    j,hj,hsc,l,hl₀,hl₁,hfreq,hweight,htotal,hC,hroom',hP,hsieve,Z,idx,hidx,hz,
    E,hE,hsel,htm,hpacket⟩ := hf
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  have hD : 0 < D := by omega
  have hpow' := (Nat.pow_le_pow_right hD (show n ≤ n' by unfold n'; omega)).trans hpow
  have hgood := hx w grid P hp hmass D hi hpow' p 𝓜 hrank hsize ι x I k hk hcut ψ F g
    hψ hF hg hno j hj hsc l hl₀ hl₁ hfreq hweight htotal hC hroom' hP hsieve
    Z idx hidx hz E hE hsel htm hpacket
    (fun j => hy n' W (by unfold n'; omega) (by unfold W; omega) j w hi hpow hE htm)
  have hlog' := hgood.logarithmic hX hh hD hk hcut hψ hweight
  rw [pow_mul]
  exact Or.inl (hlog w (hi.trans (Nat.le_self_pow (by omega : M+2 ≠ 0) _)) hlog')

end SarnakK.PrimeTransfer.ArchPeriod
