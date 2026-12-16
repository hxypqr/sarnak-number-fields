module

public import SarnakK.PhaseKSchedule
public import SarnakK.PhaseKRecenter
public import SarnakK.PhaseKHorizontal

/-!
# Separate scalar corrections and two-step comparisons on the selected graph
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




open Flatten MixedCentral

/-- The rank may depend on the model. The matrix in the horizontal
approximation is exactly the one in the two-step comparison. -/
def CentralRows {p : Presentation} (M : Realization p) (e : Coordinates K)
    {Z P : Finset (𝓞 K)} (E : Arcs Z P) {ι : Type}
    (x : ι → 𝓞 K) (g : ι → Fin p.dim → MvPolynomial (Fin dK) ℝ)
    (X T Y R : ℝ) (D r k t l s : ℕ) : Prop :=
  ∃ r' ≤ r, ∃ W : Fin r' → Fin dK → ℝ, MixedEvidence E X T Y D r' k t l W ∧
    ∃ (i : ι) (m : ℕ), 0 < m ∧ m ≤ D^t ∧
    ∃ rows : HorizontalRows.System M r' s (D^t),
      HorizontalRows.Approximation rows W
        (fun y => M.law.coord.symm (coords (g i) y))
        (Metric.closedBall (rawTime e (x i)) R) m

/-- Data to obtain by factoring and lifting the screened comparisons. -/
def Comparisons {κ : Type} (requests : κ → LiftRequest) (costs : κ → LiftBudget)
    (A₀ : ℝ) (u₁ d₁ k₁ u₂ d₂ k₂ : ℕ) (T₀ : ArchPeriod K) (e : Coordinates K) (A : BallSupply K)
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
        ((∀ x y : M.G, Commute x y) ∧
          ScalarJets e E (fun z => MvPolynomial.C (l:ℝ)*g (idx z) j)
            X (X/v) (α*Y) A₀ D u₁ d₁ k₁) ∨
        CentralRows M e E x g X (X/v) (α*Y) (β*H) D (r+1) k₂ u₂ d₂ t

def ComparisonReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ cost : LiftRequest → LiftBudget, ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ t q : ℕ, s ≤ t ∧ 0 < q ∧
    ∃ T₀ : ArchPeriod K, (2*L*4)^2 < Real.exp T₀.step ∧
    ∀ R C M₀ α γ d : ℝ, ∀ N : ℕ, 0 < M₀ → 0 < α → 0 < γ → 0 < d →
    0 < C → SlideGeometry e R N →
    ∀ A₀ : ℝ, 1 ≤ A₀ →
    ∃ (κ : Type) (_ : Fintype κ) (requests : κ → LiftRequest),
    ∃ u₁ d₁ k₁ u₂ d₂ k₂ w₀ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧
      rowPower (r+1) u₂ d₂ ≤ q ∧ ∀ W ≥ w₀,
    ∃ n : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^n ≤ 2^i →
        Comparisons requests (cost ∘ requests) A₀ u₁ d₁ k₁ u₂ d₂ k₂ T₀ e A P L X β c R C M₀ α γ d J i u H r s D t q N B W


theorem rowPower_mono {i j : ℕ} (h : i ≤ j) (t l : ℕ) :
    rowPower i t l ≤ rowPower j t l := by
  unfold rowPower relationPower
  gcongr

set_option maxHeartbeats 3000000 in
theorem ComparisonReduction.prepared {A : BallSupply K} {e : Coordinates K} {a b : ℕ}
    (ha : 0 < a) (hb : 1 < b) (h : ComparisonReduction A e a b) :
    PreparedReduction A e a b := by
  intro cost B hB J hJ L β c hL hβ hc r s
  obtain ⟨t,q,ht,hq,T₀,hT₀,hs⟩ := h cost B hB J hJ L β c hL hβ hc r s
  refine ⟨t,q,ht,hq,T₀,hT₀,?_⟩
  intro R C M₀ α γ d N hM₀ hα hγ hd hC hroom
  obtain ⟨A₀,hA₀,hjets⟩ :=
    good_of_shifted_jets T₀ A e ha hb B J hL hβ hroom.pos hC hM₀ hα hγ hd
  obtain ⟨κ,inst,requests,u₁,d₁,k₁,u₂,d₂,k₂,w₀,hu₁,hu₂,hq',hr⟩ :=
    hs R C M₀ α γ d N hM₀ hα hγ hd hC hroom A₀ hA₀
  refine ⟨κ,inst,requests,w₀+(8+12*(r+1)+k₂+12),?_⟩
  intro W hW
  obtain ⟨n,hw⟩ := hr W (by omega)
  let n' := n+slopePower u₁ d₁*100+mixedPower u₂ d₂*100
  refine ⟨n',totalPower u₁ d₁,Flatten.rowPower u₁ d₁ k₁,?_⟩
  have hhor := fun j => horizontal_window T₀ A ha hb B J (enlargement β)
    (enlargement_pos _) (by linarith : 0 < 2*L) hroom.pos hC hα hγ hd hM₀ j k₂ u₂ d₂ hu₂
  filter_upwards [hw,hjets u₁ d₁ k₁ hu₁,
    (eventually_all_finite (Set.finite_Iic (r+1))).mpr (fun j _ => hhor j)]
    with X hx hab hmix
  intro i u H w grid P hp hmass D hi hpow
  have he (v : ℕ) (hv : v ≤ n') :=
    (Nat.pow_le_pow_right (by omega : 0 < D) hv).trans hpow
  intro p M hdim hsize ι hi' x I k hk hcut ψ F g hψ hF hg hno j hj hsc l hl hl' hfreq
    f v Y hvert htot hC' hN hP hsieve Z idx hidx hz E hE hsel htm hpacket hlifts
  have hcard := lt_of_lt_of_le (by positivity) hP
  have hcomp := hx w grid P hp hmass D hi (he n (by unfold n'; omega))
    p M hdim hsize ι x I k hk hcut ψ F g hψ hF hg hno j hj hsc l hl hl' hfreq
    hvert htot hC' hN hP hsieve Z idx hidx hz E hE hsel htm hpacket hlifts
  rcases hcomp with ⟨hcomm,hs₁⟩|⟨r',hr',W',hs₂,i',m,hm,hm',rows,hrows⟩
  · exact hab w hi (he _ (by unfold n'; omega))
      (by omega : 2 ≤ lastPower K B W+W+2) hE hcard hpacket hsize hj hsc hcomm hF
      hfreq hidx hz hcut hs₁
  obtain ⟨φ,m',h₁,h₂,h₃⟩ := hmix r' hr' w hi (he _ (by unfold n'; omega))
    (by omega : 8+12*r'+k₂+12 ≤ lastPower K B W+W+2) hE hcard hpacket
    _ _ ((rowPower_mono hr' _ _).trans hq') hm hm' hs₂ rows hrows
  exact (hno i' φ m' h₁ h₂ h₃).elim

end SarnakK.PrimeTransfer.ArchPeriod
