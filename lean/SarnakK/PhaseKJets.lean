module

public import SarnakK.PlaneKCorrected
public import SarnakK.PhaseKAbelian

/-!
# The scalar comparison needs only integral corrections and derivative estimates
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open SimLift MarkGraph Flatten OrdinaryLaw Malcev


open Filter

variable {a b : ℕ} {R : ArchPeriod K}


open MvPolynomial

/-- Data on a single subgraph after subtracting rational polynomials.
The logarithmic coordinates are taken at the graph vertices. -/
def ScalarJets {Z P : Finset (𝓞 K)} (e : Coordinates K)
    (E : Arcs Z P) (U : ↥Z → MvPolynomial J ℝ)
    (X T Y A : ℝ) (D t d u₀ : ℕ) : Prop :=
  ∃ G ⊆ E, ((D:ℝ)^t)⁻¹*Y*(P.card:ℝ)^2 ≤ (G.card:ℝ) ∧
    ∃ (r : ↥Z → MvPolynomial J ℝ) (K₀ K₁ : ℝ),
      A ≤ K₀ ∧ K₀ ≤ (D:ℝ)^t ∧ 0 ≤ K₁ ∧ K₁ ≤ (D:ℝ)^t ∧
      Ends G (fun z => ∃ (m : ℕ) (Q : MvPolynomial J ℤ), 0 < m ∧ m ≤ D^t ∧
        C (m:ℝ)*r z = realPoly Q) ∧
      let Ψ := fun z => liftedJet e z.val T (U z-r z)
      Matches G (logDisplacement T) Ψ d K₀ ∧
      (Ends G fun z => Level (Ψ z) (d+1) K₀ K₁) ∧
      Ends G (fun z => ∀ j, |Ψ z j 0 Fin.elim0 0| ≤ X^u₀)

set_option maxHeartbeats 2000000 in
theorem good_of_scalar_jets (R : ArchPeriod K) (A : BallSupply K)
    (ha : 0 < a) (hb : 1 < b) (B J₀ v : ℕ) (hv : 0 < v)
    {L L₀ R₀ C M₀ α γ δ : ℝ} (_hL : 0 < L) (hl : 0 < L₀) (hr : 0 < R₀)
    (hc : 0 < C) (hm₀ : 0 < M₀) (hα : 0 < α) (hγ : 0 < γ) (hd : 0 < δ)
    (t d u₀ : ℕ) (_ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D j₀ : ℕ}, MarkedWindow a b B J₀ i u H X →
      i+1 ≤ D → D^(slopePower t d*100) ≤ 2^i → 2 ≤ j₀ →
      let h := v*H
      let T := X/(h:ℝ)
      let Y := α*T^dK
      ∀ {Z : Finset (𝓞 K)} {E : Arcs Z (A.T (2^u))} {F₀ : ↥Z → 𝓞 K → ℂ}
        {N : ℕ} {θ : ℝ},
      Rich Z (A.T (2^u)) E F₀ h (2^u) N L₀ X R₀ C θ → 0 < (A.T (2^u)).card →
      R.JointPackets E Y M₀ (γ*T^dK) (primeError (2^u)) X (δ*X/h) j₀ →
      ∀ {e : Coordinates K} {ι : Type} {I : ι → Set (𝓞 K)} {x : ι → 𝓞 K}
        {p : Presentation} {𝓜 : Realization p} {j : Fin p.dim} {l : ℤ} {s : ℕ}
        {F : ι → Space p.dim → ℂ} {g : ι → Fin p.dim → MvPolynomial J ℝ},
      NilSize 𝓜 s D → (∀ i, i ≤ j) → SingleCenter 𝓜 j →
      (∀ x y : 𝓜.G, Commute x y) → (∀ i, p.chart.Observable p.L (F i)) →
      (∀ i x t, F i (𝓜.law.coord (x*𝓜.law.axis j t)) =
        fourier l (t : AddCircle (1:ℝ)) * F i (𝓜.law.coord x)) →

      ∀ {idx : ↥Z → ι} {A₀ : ℝ}, Function.Injective idx → (∀ z, z.val = x (idx z)) →
      1 ≤ A₀ → (∀ i, LogBox (x i) (I i) T H L A₀) →
      (∀ i, ChartInverse e (x i) (I i) T) →
      ScalarJets e E (fun z => MvPolynomial.C (l:ℝ)*g (idx z) j)
        X T Y A₀ D t d u₀ →
      GoodVertices e x I (fun i n => F i (coords (g i) (rawTime e n))) X H D
        (totalPower t d) (rowPower t d u₀) := by
  filter_upwards [good_at_scale R A ha hb B J₀ v hv _hL hl hr hc hm₀ hα hγ hd t d u₀ _ht]
    with X hx
  intro i u H D j₀ hw hi hpow hj₀ h T Y Z E F₀ N θ rich hcard packet e ι I x p 𝓜 j l s F g
    hm hj hsc hab hf hfreq idx A₀ hin hz ha₀ hbox hchart hjet
  obtain ⟨G,hG,hsize,r,K₀,K₁,hk,hk',h₁,h₁',hint,hmatch,hlast,hfirst⟩ := hjet
  refine hx hw hi hpow hj₀ rich hcard packet hG hsize hm hj hsc hab hf hfreq
    (ha₀.trans hk) hk' h₁ h₁' (fun z => liftedJet_along e z.val T
      (MvPolynomial.C (l:ℝ)*g (idx z) j-r z) d)
    hmatch hlast hfirst hin (fun i => ⟨fun n hn => ((hbox i).small n hn).trans hk,
      (hbox i).lip⟩) ?_
  have aux (z : ↥Z) (h : ∃ (m : ℕ) (Q : MvPolynomial J ℤ), 0 < m ∧ m ≤ D^t ∧
        MvPolynomial.C (m:ℝ)*r z = realPoly Q) :
      Corrected e (x (idx z)) (I (idx z)) (g (idx z) j) l T (D^t)
        (liftedJet e z.val T (MvPolynomial.C (l:ℝ)*g (idx z) j-r z)) := by
    obtain ⟨m,Q,hm',he,hq⟩ := h
    rw [hz z]
    exact corrected_of_rational (hchart _) rfl hm' he hq
  intro a ha'
  exact ⟨aux _ (hint a ha').1,aux _ (hint a ha').2⟩

end SarnakK.PrimeTransfer.ArchPeriod
