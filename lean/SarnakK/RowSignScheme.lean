module

public import SarnakK.RowSignSimultaneous
public import SarnakK.RowSignLower
public import SarnakK.RowSignPrices
public import SarnakK.WalkGraph
public import SarnakK.SignBridgeLiftScheme

/-!
# Using a joint spectral estimate and the terminal budget on an arbitrary subgraph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


open RobustSet Frequency MeasureTheory
variable {Ω Λ : Type} [MeasurableSpace Ω] [Fintype Λ] {μ : Measure Ω}
    {Y Q L C C₀ ε σ η δ R : ℝ} {b : ℕ}
local notation "dK" => Module.finrank ℚ K

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter
variable {F : Arcs I P} {X M : ℝ} {a B m l p : ℕ}

omit [NumberField K] in
theorem edge_subgraph (data : EdgeData μ Λ F Y P.card C R η) (hs : G ⊆ F) :
    Nonempty (EdgeData μ Λ G Y P.card C R η) :=
  ⟨{data with cover := fun x y p q hh => data.cover x y p q (hs hh)}⟩

set_option maxHeartbeats 2500000 in
theorem Network.by_scheme {lad : Ladder A.law.scale T k} {D : ℕ}
    (scheme : CostScheme a) (h : Network G S t)
    (hs : G ⊆ F) (joint : Joint F Y C R η (X^terminalPower K m B d))
    (ready : TerminalReady F C Y Q X D B m d l) (hl : p*a ≤ l) (hD' : 1 ≤ (D:ℝ))
    (hY : 0 < Y) (hL : 0 < L) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hw : 0 ≤ R)
    (hc₁ : 1 ≤ L/Y*C) (hc₂ : L/Y*C ≤ (D:ℝ)^p)
    (hn : (Real.log X)^2 ≤ (n:ℝ))
    (hD : 1000 ≤ (D:ℝ)^p) (hdK : (dK:ℝ) ≤ (D:ℝ)^p)
    (ht' : 1 ≤ t*(D:ℝ)^p)
    (hN : ((D:ℝ)^p*((n:ℝ)+1))^a ≤ P.card)
    (hsize : ((D:ℝ)^p*((n:ℝ)+1))^a ≤ L)
    (hε : (1/Y)*(2*η^2)*R ≤ (((D:ℝ)^p*((n:ℝ)+1))^a)⁻¹)
    (band : Band e P Q C₀) (sep : ∃ a : ℕ, A.h = (a:ℝ) ∧ SeparatedCentres I a)
    (ht : 1 ≤ T) (hvalid : W.Valid A G T k)
    (hfit : A.Fits Q C₀ (lad.cost 51) (lad.deg 51))
    (hfree : ∀ x ∈ S, A.Eligible x (lad.cost 51) (lad.deg 51))
    (prices : Prices A C₀ lad ((D:ℝ)^p))
    (initial : A.M = 1) (degree : A.d = d) (err : W.ErrorBound G z d E)
    (he : 0 ≤ E) (he' : E ≤ X^m)
    (growth : ∀ j : Fin d, Growth (allPull e d j) P (j.val+1) (Q^(d+1))) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 2 ∧ 1 ≤ s*(D:ℝ)^l ∧
      Lifted W G S s (8*C/Y/s) (X^terminalPower K m B d) z d (D^(1+(l+1)*2)) := by
  have hM : 0 < (D:ℝ)^p := lt_of_lt_of_le (by norm_num) hD
  have hp : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hN
  have hti : t⁻¹ ≤ (D:ℝ)^p := (inv_le_iff_one_le_mul₀ h.pos).mpr (by rwa [mul_comm])
  obtain ⟨σ,δ,hr,toll,hσ⟩ := scheme hD prices.close prices.frame (shiftCost_one _ _ _)
    prices.classes prices.marks hdK (by positivity) hc₂ h.pos hti hN hsize (by positivity) hε
  rw [← pow_mul] at hσ
  obtain ⟨Ω,Λ,_,_,ν,data,_⟩ := joint
  obtain ⟨edges⟩ := edge_subgraph data hs
  have hg := h.layer hp hc₁ hr.seeds
  have hσ' := hσ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD' hl) hg.pos.le)
  refine ⟨_,hg.pos,hg.degree_le_two hp,hσ',?_⟩
  exact h.simultaneous edges hY hL hp hcap hc hw hr band sep ht hvalid hfit hfree toll
    initial degree err growth (ready hs hg hσ' he he' hn)

end SarnakK.SimLift
