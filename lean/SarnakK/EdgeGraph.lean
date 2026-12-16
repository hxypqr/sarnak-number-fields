module

public import SarnakK.EdgeJointWindow
public import SarnakK.SignBridgeGraphExtract

/-!
# Simultaneous graph extraction and spectral estimates at any fixed conductor exponent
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


open MarkGraph OrdinaryLaw Filter Malcev
local notation "V" => mixedEmbedding.mixedSpace K

set_option maxHeartbeats 2400000 in
theorem spectral_graph (hK : Hypothesis K) (hn : NormAlternative K)
    (hg : ConductorEstimate K) {U A : BallSupply K}
    (hin : Metric.ball (1:V) A.r ⊆ Metric.ball (1:V) (U.r/2))
    (hA : ThinBall A) {e : Coordinates K}
    {a b J : ℕ} (ha : 0 < a) (hb : 32 ≤ b) (hJ : 0 < J)
    {L β c : ℝ} (hL : 1 < L) (hβ : 0 < β) (hc : 0 < c) (B : ℕ)
    (r s m : ℕ) :
    ∃ R C M₀ α γ : ℝ, ∃ N n : ℕ, 0 < n ∧ 0 < M₀ ∧ 0 < α ∧ 0 < γ ∧ ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
      ∀ {p : Presentation} {M : Realization p}, p.dim = r → NilSize M s D →
      ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {k : ℕ},
      k ≤ D → CutWindows e x I L X H β c k →
      ∀ {ψ : ι → 𝓞 K → ℂ} {F : ι → Space p.dim → ℂ} {g : ι → 𝓞 K → Space p.dim},
      WindowPeriod ψ D → (∀ j, p.chart.Observable p.L (F j)) →
      (∀ j, LatticeTrajectory e s (g j)) →
      X^dK/(D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ (fun j => F j ∘ g j) →
      0 < C ∧ SlideGeometry e R N ∧ 2^i ≤ (A.T (2^u)).card ∧
      SieveRoom K D m (2^u) H (A.T (2^u)).card C ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ (fun j => F j ∘ g j) (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((D:ℝ)^5)⁻¹ ∧
        Joint E (α*(X/((enlargement β*H : ℕ):ℝ))^dK) M₀
          (γ*(X/((enlargement β*H : ℕ):ℝ))^dK) (2*primeError (2^u)) (X^j) := by
  obtain ⟨c₀,M₀,_,hM₀,hw⟩ := rich_joint hK hn hg (by linarith : 1 < 2*L) hin
  obtain ⟨R,C,N,n,hn',hgap,h⟩ := ar_graph (e:=e) hA ha (by omega : 1 < b)
    hJ hL hβ hc B c₀ r s m
  obtain ⟨α,γ,hα,hγ,ht⟩ := joint_window hw a b B J hb β R N hgap
  refine ⟨R,C,M₀,α,γ,N,n,hn',hM₀,hα,hγ,fun j => ?_⟩
  filter_upwards [h,ht j] with X hx hx'
  intro i u H W hgrid P hp hm D hD hn'' p M hdim hsize ι inst x I k hk w ψ F g hψ hF hg' htot
  obtain ⟨hC,hN,hP,hs,Z,idx,hidx,hz,E,hE⟩ :=
    hx W hgrid P hp hm D hD hn'' hdim hsize hk w hψ hF hg' htot
  exact ⟨hC,hN,hP,hs,Z,idx,hidx,hz,E,hE,hx' W hN.pos hE⟩

end SarnakK.PrimeTransfer.ArchPeriod
