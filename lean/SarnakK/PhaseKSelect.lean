module

public import SarnakK.PhaseKReduction
public import SarnakK.PlaneKSelect

/-!
# Individual correlations before the extraction of the graph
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



/-- The frequency, final axis, trajectories and the screened edge labels
belong to one realization, even when the lifts use different degrees. -/
def SelectedPacketFamily (T₀ : ArchPeriod K) (e : Coordinates K) (A : BallSupply K)
    (P : Finset (𝓞 K)) (L X β c R C M₀ α γ d : ℝ)
    (J i u H r s D t q N B w : ℕ) : Prop :=
  ∃ (p : Presentation) (M : Realization p), p.dim = r+1 ∧ NilSize M s D ∧
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝓞 K) (I : ι → Set (𝓞 K)) (k : ℕ),
    k ≤ D ∧ CutWindows e x I L X H β c k ∧
    ∃ (ψ : ι → 𝓞 K → ℂ) (F : ι → Space p.dim → ℂ)
      (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ),
      WindowPeriod ψ D ∧ (∀ j, p.chart.Observable p.L (F j)) ∧
      (∀ j i, (g j i).totalDegree ≤ s) ∧
      (∀ j, ∀ w : HorizontalForm M t (D^q), ∀ a : ℕ, 0 < a → a ≤ D^q →
        ¬ Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) a (D^q:ℕ)) ∧
      ∃ j : Fin p.dim, (∀ i, i ≤ j) ∧ SingleCenter M j ∧
      ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ D ∧
      (∀ i x t, F i (M.law.coord (x*M.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (M.law.coord x)) ∧
      let f := fun j n => F j (coords (g j) (rawTime e n))
      let v := enlargement β*H
      let Y := (X/(v:ℝ))^dK
      (∀ j, (H:ℝ)^dK/(D:ℝ)^2 ≤ vertexWeight I L X (markedSignal A P J u) ψ f j) ∧
      X^dK/(2*D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ f ∧
      0 < C ∧ SlideGeometry e R N ∧ 2^i ≤ (A.T (2^u)).card ∧
      SieveRoom K (2*D) (screening (r+1) t q) (2^u) H (A.T (2^u)).card C ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ ∧
        Selectable Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          v (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
          (fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) ∧
        AllTerminal E M₀ α γ (2^u) X Y D B w ∧
        T₀.JointPackets E (α*Y) M₀ (γ*Y) (primeError (2^u)) X (d*X/v)
          (lastPower K B w+w+2)

/-- A reduction only for screened graphs. The number of positive
degrees and the polynomial cost exponent can be chosen after the
volume and expansion constants are known. -/
def SelectedPacketReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∃ T₀ : ArchPeriod K, (2*L*4)^2 < Real.exp T₀.step ∧
    ∀ R C M₀ α γ d : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ → 0 < d →
    ∃ W n M T : ℕ, dK+1 ≤ W ∧ 0 < n ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        SelectedPacketFamily T₀ e A P L X β c R C M₀ α γ d J i u H r s D t q N B W →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) T ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

set_option maxHeartbeats 2800000 in
theorem SelectedPacketReduction.vertical (hK : Hypothesis K) (hn : NormAlternative K)
    (hg : ConductorEstimate K) {U A : BallSupply K}
    (hin : Metric.ball (1:V) A.r ⊆ Metric.ball (1:V) (U.r/2))
    (hA : ThinBall A) {e : Coordinates K} {a b : ℕ} (ha : 0 < a) (hb : 32 ≤ b)
    (h : SelectedPacketReduction A e a b) : VerticalReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,T₀,hT₀,hs⟩ := h B hB J hJ L β c hL hβ hc r s
  obtain ⟨R,C,M₀,α,γ,d,N,n₀,hn₀,hM₀,hα,hγ,hd₀,hg₀⟩ :=
    packet_graph (e:=e) T₀ hK hn hg hin hA ha hb (by omega : 0 < J)
      hL hT₀ hβ hc B (r+1) s t q
  obtain ⟨W,n,M,T,_,hn',hM,hw⟩ := hs R C M₀ α γ d N hM₀ hα hγ hd₀
  let j := lastPower K B W
  let k := n₀+n+(1+(W+1)*2+1)
  have hk : 0 < k := by unfold k; omega
  refine ⟨t,2*q,2*k,2*M,T,ht,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [select_vertical e ha (by omega : 1 < b) B J hL hβ hc,hw,hg₀ (j+W+2),eventually_ge_atTop (1:ℝ),all_walk_graph A a b B J hb hα hγ hM₀ C W] with X hselect hr hf hx hv
  intro i u H w grid P hp hmass D hd hpow hnone
  have hD : 0 < D := by omega
  have hX : 0 ≤ X := zero_le_one.trans hx
  have hd₂ := hd.trans (Nat.le_self_pow (by decide : 2 ≠ 0) D)
  rw [pow_mul] at hpow
  have hd' (v : ℕ) (hh : v ≤ k) := (Nat.pow_le_pow_right
    (by omega : 0 < D^2) hh).trans hpow
  have hle : (D^2)^M ≤ D^(2*M) := by rw [pow_mul]
  have hresult :
      ArchWitness e (markedSignal A P J u) L X H β c ((D^2)^M) T ∨
      NilFamily e (markedSignal A P J u) L X H β c r M ((D^2)^M) := by
    apply hr w grid P hp hmass (D^2) hd₂ (hd' n (by unfold k; omega))
    obtain ⟨p,𝓜,hdim,hsize,ι,hι,x,I,a',ha',hW,ψ,F,g,hψ,hF,hg',hno,j₀,hj,hsc,ℓ,hℓ,hℓ',hfreq,hvertex,htotal⟩ := hselect w hd hnone
    obtain ⟨hC,hN,hP,hroom,Z,idx,hidx,hz,E,hE,hsel,hjoint⟩ :=
      hf w grid P hp hmass (D^2) hd₂ (hd' n₀ (by unfold k; omega)) hdim hsize ha' hW
        hψ hF hg' hno htotal
    have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
    refine ⟨p,𝓜,hdim,hsize,ι,hι,x,I,a',ha',hW,ψ,F,g,hψ,hF,hg',hno,
      j₀,hj,hsc,ℓ,hℓ,hℓ',hfreq,hvertex,htotal,hC,hN,hP,hroom,Z,idx,hidx,hz,E,hE,hsel,?_,hjoint⟩
    exact hv w hd₂ (hd' _ (by unfold k; omega))
      (Nat.mul_pos (enlargement_pos _) (Nat.cast_pos.mp hH)) hE (hjoint.1.lower
        (pow_le_pow_right₀ hx (show j ≤ j+W+2 by omega)))
  rcases hresult with h|h
  · exact Or.inl (h.raise hX (Nat.cast_nonneg _) (by positivity) hle)
  exact Or.inr (h.mono hX le_rfl (by omega) (by positivity) hle)

end SarnakK.PrimeTransfer.ArchPeriod
