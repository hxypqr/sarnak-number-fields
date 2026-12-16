module

public import SarnakK.PhaseKWindow
public import SarnakK.SignBridgeGraphClean

/-!
# One graph for horizontal screening, lifting and finite quotient estimates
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
theorem packet_graph (T : ArchPeriod K) (hK : Hypothesis K) (hn : NormAlternative K)
    (hg : ConductorEstimate K) {U A : BallSupply K}
    (hin : Metric.ball (1:V) A.r ⊆ Metric.ball (1:V) (U.r/2))
    (hA : ThinBall A) {e : Coordinates K}
    {a b J : ℕ} (ha : 0 < a) (hb : 32 ≤ b) (hJ : 0 < J)
    {L β c : ℝ} (hL : 1 < L) (hT : (2*L*4)^2 < Real.exp T.step) (hβ : 0 < β) (hc : 0 < c) (B : ℕ)
    (r s t q : ℕ) :
    ∃ R C M₀ α γ d : ℝ, ∃ N n : ℕ, 0 < n ∧ 0 < M₀ ∧ 0 < α ∧ 0 < γ ∧ 0 < d ∧ ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
      ∀ {p : Presentation} {M : Realization p}, p.dim = r → NilSize M s D →
      ∀ {ι : Type} [Fintype ι] {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {k : ℕ},
      k ≤ D → CutWindows e x I L X H β c k →
      ∀ {ψ : ι → 𝓞 K → ℂ} {F : ι → Space p.dim → ℂ} {g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ},
      WindowPeriod ψ D → (∀ j, p.chart.Observable p.L (F j)) →
      (∀ j i, (g j i).totalDegree ≤ s) →
      (∀ j, ∀ w : HorizontalForm M t (D^q), ∀ d : ℕ, 0 < d → d ≤ D^q →
        ¬ Horizontal.Relation t (fun y => w.value (M.law.coord.symm (coords (g j) y)))
          (Metric.closedBall (rawTime e (x j)) (β*H)) d (D^q:ℕ)) →
      let f := fun j n => F j (coords (g j) (rawTime e n))
      X^dK/(2*D:ℝ) ≤ windowTotal I L X (markedSignal A P J u) ψ f →
      0 < C ∧ SlideGeometry e R N ∧ 2^i ≤ (A.T (2^u)).card ∧
      SieveRoom K (2*D) (screening r t q) (2^u) H (A.T (2^u)).card C ∧
      ∃ Z : Finset (𝓞 K), ∃ idx : ↥Z → ι, Function.Injective idx ∧
        (∀ z, z.val = x (idx z) + centredOffset e (β*H)) ∧
        ∃ E, Rich Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹ ∧
        Selectable Z (A.T (2^u)) E (fun z => piece I ψ f (idx z))
          (enlargement β*H) (2^u) N (2*L) X R C ((2*D:ℝ)^5)⁻¹
          (fun a => FreeLabel e M t (D^q) (x (idx a.1)) (β*H) (g (idx a.1)) a.2.val) ∧
        T.JointPackets E (α*(X/((enlargement β*H : ℕ):ℝ))^dK) M₀
          (γ*(X/((enlargement β*H : ℕ):ℝ))^dK) (primeError (2^u)) X
          (d*X/((enlargement β*H : ℕ):ℝ)) j := by
  obtain ⟨c₀,M₀,_,hM₀,hw⟩ := T.rich_packets hK hn hg (by linarith : 1 < 2*L) hT hin
  obtain ⟨R,C,N,n,hn',hgap,h⟩ := ar_clean (e:=e) hA ha (by omega : 1 < b)
    hJ hL hβ hc B c₀ r s t q
  obtain ⟨α,γ,d,hα,hγ,hd,ht⟩ := packet_window hw a b B J hb β R N hgap
  refine ⟨R,C,M₀,α,γ,d,N,n,hn',hM₀,hα,hγ,hd,fun j => ?_⟩
  filter_upwards [h,ht j] with X hx hx'
  intro i u H W hgrid P hp hm D hD hn'' p M hdim hsize ι inst x I k hk w ψ F g hψ hF hg' hno f htot
  obtain ⟨hC,hN,hP,hs,Z,idx,hidx,hz,E,hE,hsel⟩ :=
    hx W hgrid P hp hm D hD hn'' hdim hsize hk w hψ hF hg' hno htot
  exact ⟨hC,hN,hP,hs,Z,idx,hidx,hz,E,hE,hsel,hx' W hN.pos hE⟩

end SarnakK.PrimeTransfer.ArchPeriod
