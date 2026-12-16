module

public import SarnakK.PhaseKLifts
public import SarnakK.PlaneKGood

/-!
# A local criterion on every selected graph with the simultaneous lifts supplied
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



/-- Only a statement about phases is needed here. In dimension one
it is enough to approximate on a large set of vertices. In higher
dimension the intended route excludes the data by a horizontal relation. -/
def GoodPhase {κ : Type} (requests : κ → LiftRequest) (costs : κ → LiftBudget)
    (loss height : ℕ) (T₀ : ArchPeriod K) (e : Coordinates K) (A : BallSupply K)
    (P : Finset (𝓞 K)) (L X β c R C M₀ α γ d : ℝ)
    (J i u H r s D t q N B w : ℕ) : Prop :=
  ∀ (p : Presentation) (M : Realization p), p.dim = r+1 → NilSize M s D →
    ∀ (ι : Type) [Fintype ι] (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D → CutWindows e x I L X H β c k →
    ∀ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D → (∀ j, p.chart.Observable p.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) →
      (∀ j, ∀ w : HorizontalForm M t (D^q), ∀ a : ℕ, 0 < a → a ≤ D^q →
        ¬ Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) a (D^q:ℕ)) →
      ∀ j : Fin p.dim, (∀ i, i ≤ j) → SingleCenter M j →
      ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ D →
      (∀ i x t, F i (M.law.coord (x*M.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (M.law.coord x)) →
      let f := fun j n => F j (coords (g j) (rawTime e n))
      let v := enlargement β*H
      let Y := (X/(v:ℝ))^dK
      (∀ j, (H:ℝ)^dK/(D:ℝ)^2 ≤ vertexWeight I L X (markedSignal A P J u) ψ f j) →
      X^dK/(2*D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ f →
      0 < C → SlideGeometry e R N → 2^i ≤ (A.T (2^u)).card →
      SieveRoom K (2*D) (screening (r+1) t q) (2^u) H (A.T (2^u)).card C →
      ∀ Z : Finset (𝓞 K), ∀ idx : ↥Z → ι, Function.Injective idx →
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) →
        ∀ E : Arcs Z (A.T (2^u)), Rich Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ →
        Selectable Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
          (fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) →
        AllTerminal E M₀ α γ (2^u) X Y D B w →
        T₀.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/v)
          (lastPower K B w+w+2) →
        (∀ j, LiftsOn e E X v D B (requests j) (costs j)) →
        GoodVertices e x I f X H D loss height

def LocalPhaseReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∃ T₀ : ArchPeriod K, (2*L*4)^2 < Real.exp T₀.step ∧
    ∀ R C M₀ α γ d : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ → 0 < d →
    0 < C → SlideGeometry e R N →
    ∃ (κ : Type) (_ : Fintype κ) (requests : κ → LiftRequest),
    ∀ costs : κ → LiftBudget, ∃ w₀ : ℕ, ∀ W ≥ w₀,
    ∃ n M T : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        GoodPhase requests costs M T T₀ e A P L X β c R C M₀ α γ d J i u H r s D t q N B W

set_option maxHeartbeats 2200000 in
theorem LocalPhaseReduction.selected {A : BallSupply K} {e : Coordinates K} {a b : ℕ}
    (ha : 0 < a) (hb : 100000000 ≤ b) (h : LocalPhaseReduction A e a b) :
    SelectedPacketReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,T₀,hT₀,hs⟩ := h B hB J hJ L β c hL hβ hc r s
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
  obtain ⟨costs,n₀,w₁,hl⟩ := finite_lifts A e a b B J hb (2*L) β R C M₀ α γ N
    (by linarith) hroom.2.pos hroom.1 hM₀ hα hγ hN requests
  obtain ⟨w₀,hr'⟩ := hr costs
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
