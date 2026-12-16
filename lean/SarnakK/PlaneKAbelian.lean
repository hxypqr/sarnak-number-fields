module

public import SarnakK.PlaneKIntegrate

/-!
# The abelian comparison from corrected gradients on a labelled graph

The graph has one common operator estimate. Its restriction for the
comparison only needs matching jets, a top-derivative bound and the
rational polynomial corrections, with no given common logarithmic row.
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

variable {Z P : Finset (𝓞 K)} {E G : Arcs Z P} {F₀ : ↥Z → 𝓞 K → ℂ}
    {Q N h k s D M R d : ℕ} {L X H B C θ Y Y₀ C₀ L₀ W ε ρ S T A U V₀ : ℝ}
    {ι : Type} {I : ι → Set (𝓞 K)} {e : Coordinates K}
    {x : ι → 𝓞 K} {p : Presentation} {𝓜 : Realization p} {j : Fin p.dim} {l : ℤ}

theorem flat_row_size {A : Jet J J} {a : J → ℝ} (hy : 0 ≤ Y₀) (hb : 0 ≤ B)
    (hf : Flat A d B C a) (hh : ∀ j, |A j 0 Fin.elim0 0| ≤ U) :
    ∀ j, |(Y₀ • a) j| ≤ Y₀*(C+U) := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hy]
  refine mul_le_mul_of_nonneg_left ?_ hy
  have hv := hf.1 j 0 (by simpa using hb)
  have ht := hh j
  rw [abs_le] at hv ht ⊢
  constructor <;> linarith

set_option maxHeartbeats 2200000 in
theorem good_of_corrected
    {F : ι → Space p.dim → ℂ} {g : ι → Fin p.dim → MvPolynomial J ℝ}
    (hm : NilSize 𝓜 s D) (hj : ∀ i, i ≤ j) (hc : SingleCenter 𝓜 j)
    (hab : ∀ u v : 𝓜.G, Commute u v)
    (hf : ∀ i, p.chart.Observable p.L (F i))
    (ht : ∀ i x t, F i (𝓜.law.coord (x*𝓜.law.axis j t)) =
      fourier l (t : AddCircle (1:ℝ)) * F i (𝓜.law.coord x))
    (hr : Rich Z P E F₀ h Q N L₀ X V₀ A θ)
    (hop : Joint E Y C W ε T) (hY : 0 < Y) (hC : 0 < C)
    (hA : 0 < B) (hz : (Z.card:ℝ) ≤ B*Y) (hp : 0 < P.card)
    (hs : G ⊆ E) (hρ : 0 < ρ) (hG : ρ*Y*(P.card:ℝ)^2 ≤ (G.card:ℝ))
    (hε : (1/Y)*(2*ε^2)*W ≤ finalDensity J J d C B ρ/(4*cap J J d*B))
    {Δ : ((↥Z × ↥P) × (↥Z × ↥P)) → J → ℝ}
    (hS : 0 ≤ S) (hδ : NoSlope E Δ Y P.card (finalDensity J J d C B ρ) S)
    {Ψ : ↥Z → Jet J J} {R₀ R₁ : ℝ}
    (hk : 1 ≤ R₀) (h₁ : 0 ≤ R₁) (hal : ∀ z, Along (Ψ z) d)
    (hmatch : Matches G Δ Ψ d R₀) (hlast : Ends G fun z => Level (Ψ z) (d+1) R₀ R₁)
    (hfirst : Ends G fun z => ∀ j, |Ψ z j 0 Fin.elim0 0| ≤ U)
    {idx : ↥Z → ι} (hi : Function.Injective idx)
    (hbox : ∀ i, LogBox (x i) (I i) Y₀ H L R₀)
    (hcorrect : Ends G fun z => Corrected e (x (idx z)) (I (idx z))
      (g (idx z) j) l Y₀ (D^M) (Ψ z))
    (hy : 0 ≤ Y₀) (hH : 0 < H)
    (hsize : X^dK/(D:ℝ)^M ≤ finalDensity J J d C B ρ*Y*H^dK)
    (hcost : (dK:ℝ)*cost J R₀ S R₁ d*(2*L) ≤ ((D^M:ℕ):ℝ))
    (hrow : Y₀*(cost J R₀ S R₁ d + U) ≤ X^R) :
    GoodVertices e x I (fun i n => F i (coords (g i) (rawTime e n))) X H D M R := by
  obtain ⟨Ω,Λ,_,_,ν,D₀,_⟩ := hop
  have hp' : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨G',hsub,hcard,a,ha⟩ := flatten hY D₀ hC hA hz hp' hs hρ hG hε hS hδ
    hk h₁ hal hmatch hlast
  have hpos := finalDensity_pos J J d hC hA hρ
  have hcard' : 0 < (G'.card:ℝ) := lt_of_lt_of_le (by positivity) hcard
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard')
  have hw := flat_row_size hy (zero_le_one.trans hk) (ha b hb).1 (hfirst b (hsub hb)).1
  have hbudget := cost_nonneg J (zero_le_one.trans hk) hS h₁ d
  have hdim := circle_dimension hm hj hc hab
  have hphase (z : ↥Z) (hf₁ : Flat (Ψ z) d R₀ (cost J R₀ S R₁ d) a)
      (h₂ : Corrected e (x (idx z)) (I (idx z)) (g (idx z) j) l Y₀ (D^M) (Ψ z)) :=
    (h₂.integrate (hbox _) hf₁ hH hbudget hcost).phase (g:=g (idx z))
      hm hdim (hf _) (ht (idx z))
  refine good_of_edges hr (hsub.trans hs) hi hp hH.le ?_ (fun j => (hw j).trans hrow) ?_
  · refine (mul_le_mul_of_nonneg_right hsize (sq_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hH.le _)
  intro b hb
  exact ⟨hphase _ (ha b hb).1 (hcorrect b (hsub hb)).1,
    hphase _ (ha b hb).2 (hcorrect b (hsub hb)).2⟩

end SarnakK.PrimeTransfer.ArchPeriod
