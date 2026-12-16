module

public import SarnakK.EdgeModel

/-!
# Removing the spectral and arithmetic prerequisites from the remaining window problem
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


/-- A reduction only for screened graphs. The number of positive
degrees and the polynomial cost exponent can be chosen after the
volume and expansion constants are known. -/
def ScreenedReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∀ R C M₀ α γ : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ →
    ∃ m d l n M T : ℕ, dK+1 ≤ m ∧ 0 < n ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        ScreenedFamily e A P L X β c R C M₀ α γ J i u H r s D t q N B m d l →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) T ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

set_option maxHeartbeats 2800000 in
theorem ScreenedReduction.noHorizontal (hK : Hypothesis K) (hn : NormAlternative K)
    (hg : ConductorEstimate K) {U A : BallSupply K}
    (hin : Metric.ball (1:V) A.r ⊆ Metric.ball (1:V) (U.r/2))
    (hA : ThinBall A) {e : Coordinates K} {a b : ℕ} (ha : 0 < a) (hb : 32 ≤ b)
    (h : ScreenedReduction A e a b) : NoHorizontalReduction A e a b := by
  intro B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,hs⟩ := h B hB J hJ L β c hL hβ hc r s
  obtain ⟨R,C,M₀,α,γ,N,n₀,hn₀,hM₀,hα,hγ,hg₀⟩ :=
    screened_graph (e:=e) hK hn hg hin hA ha hb (by omega : 0 < J)
      hL hβ hc B (r+1) s t q
  obtain ⟨m,d,l,n,M,T,hm,hn',hM,hw⟩ := hs R C M₀ α γ N hM₀ hα hγ
  let j := terminalPower K m B d
  let k := n₀+n+(1+(l+1)*2+1)
  refine ⟨t,q,k,M,T,ht,hq,by unfold k; omega,hM,?_⟩
  filter_upwards [hw,hg₀ j,walk_graph A a b B J hb hα hγ hM₀ C m d l hm] with X hr hf hv
  intro i u H w grid P hp hmass D hd hpow hnone
  have hd' (v : ℕ) (hh : v ≤ k) := (Nat.pow_le_pow_right
    (by omega : 0 < D) hh).trans hpow
  apply hr w grid P hp hmass D hd (hd' n (by unfold k; omega))
  obtain ⟨p,𝓜,hdim,hsize,ι,hι,x,I,a',ha',hW,ψ,F,g,hψ,hF,hg',hno,htotal⟩ := hnone
  obtain ⟨hC,hN,hP,hroom,Z,idx,hidx,hz,E,hE,hsel,hjoint⟩ :=
    hf w grid P hp hmass D hd (hd' n₀ (by unfold k; omega)) hdim hsize ha' hW
      hψ hF hg' hno htotal
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  refine ⟨p,𝓜,hdim,hsize,ι,hι,x,I,a',ha',hW,ψ,F,g,hψ,hF,hg',hno,
    htotal,hC,hN,hP,hroom,Z,idx,hidx,hz,E,hE,hsel,hjoint,?_⟩
  exact hv w hd (hd' _ (by unfold k; omega))
    (Nat.mul_pos (enlargement_pos _) (Nat.cast_pos.mp hH)) hE hjoint

end SarnakK.PrimeTransfer.ArchPeriod
