module

public import SarnakK.RowSignScheme
public import SarnakK.RowSignOutcome

/-!
# Dichotomy on a selected subgraph with its physical volume normalization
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

def responsePower (p l d : ℕ) := p + (1+2*l) + (1+(l+1)*2)*d

theorem Lifted.enlarge {U' : Finset (𝓞 K)} (h : Lifted W G S t U D z d b) (hs : S ⊆ U') :
    Lifted W G U' t U D z d b := by
  obtain ⟨H,hH,hy,X,hX,h⟩ := h
  exact ⟨H,hH,hy,X,hX.trans hs,h⟩

set_option maxHeartbeats 2100000 in
theorem Network.branches {lad : Ladder A.law.scale T k} {D : ℕ} {H α T₀ : ℝ}
    (scheme : CostScheme a) (h : Network G S t)
    (hs : G ⊆ F) (joint : Joint F (α*Y) C R η (X^terminalPower K m B d))
    (ready : TerminalReady F C (α*Y) Q X D B m d l) (hl : p*a ≤ l) (hl' : p ≤ l)
    (hD' : 1 ≤ D) (hconst : 128*C/α ≤ D)
    (hY : 0 < Y) (ha : 0 < α) (hX : 0 < X) (hL : 0 < L) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hw : 0 ≤ R)
    (hc₁ : 1 ≤ L/(α*Y)*C) (hc₂ : L/(α*Y)*C ≤ (D:ℝ)^p)
    (hn : (Real.log X)^2 ≤ (n:ℝ))
    (hD : 1000 ≤ (D:ℝ)^p) (hdK : (dK:ℝ) ≤ (D:ℝ)^p)
    (ht' : 4 ≤ t*(D:ℝ)^p)
    (hN : ((D:ℝ)^p*((n:ℝ)+1))^a ≤ P.card)
    (hsize : ((D:ℝ)^p*((n:ℝ)+1))^a ≤ L)
    (hε : (1/(α*Y))*(2*η^2)*R ≤ (((D:ℝ)^p*((n:ℝ)+1))^a)⁻¹)
    (band : Band e P Q C₀) (sep : ∃ a : ℕ, A.h = (a:ℝ) ∧ SeparatedCentres I a)
    (ht : 1 ≤ T) (hvalid : W.Valid A G T k)
    (hfit : A.Fits Q C₀ (lad.cost 51) (lad.deg 51))
    (prices : Prices A C₀ lad ((D:ℝ)^p))
    (degree : A.d = d) (err : W.ErrorBound G z d E)
    (he : 0 ≤ E) (he' : E ≤ X^m)
    (growth : ∀ j : Fin d, Growth (allPull e d j) P (j.val+1) (Q^(d+1)))
    (model : Model A I z H) (book : LocalBook W A G T₀) :
    Outcome A W G S z H T₀ Y (X^terminalPower K m B d) (D^responsePower p l d) := by
  subst d
  let j := responsePower p l A.d
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast hD'
  have hp := h.pos
  have ht₁ : 1 ≤ t*(D:ℝ)^l :=
    (le_trans (by norm_num : (1:ℝ) ≤ 4) ht').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hl') hp.le)
  have hready := ready hs h ht₁ he he' hn
  obtain ⟨_,route,_⟩ := hready.walk
  have hv := volume_quotient hY ha hc hp (Nat.cast_nonneg _) hconst ht₁
    (h.card_lower route.one hready.nonneg hready.spread)
  have hP : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hN
  have hroom := volume_floor (p := p) (j := j) hd hY.le
    (by unfold j responsePower; omega) hv
  rcases prices.dichotomy h hP _ hroom with hor | ⟨S',hS',net,free⟩
  · refine Or.inl ?_
    rw [Nat.cast_pow]
    exact hor.raise (pow_le_pow_right₀ hd (by unfold responsePower; omega))
  have ht₂ : 1 ≤ t/4*(D:ℝ)^p := by linarith only [ht']
  obtain ⟨s,hs₀,hs₂,hsl,result⟩ := net.by_scheme scheme hs joint ready hl hd
    (mul_pos ha hY) hL hcap hc hw hc₁ hc₂ hn hD hdK ht₂ hN hsize hε
    band sep ht hvalid hfit free prices book.initial rfl err he he' growth
  exact (result.enlarge hS').outcome hD' ha hc hY hconst hs₀ hs₂ hsl
    (by unfold responsePower; omega) (by unfold responsePower; omega)
    h.subset (by positivity) model book

end SarnakK.SimLift
