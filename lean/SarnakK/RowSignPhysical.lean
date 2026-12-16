module

public import SarnakK.RowSignBranches
public import SarnakK.RowSignRichGeometry
public import SarnakK.RowSignSpaceBudget

/-!
# A complete lifting step over a marked window
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open PrimeTransfer PrimeTransfer.ArchPeriod PrimeTransfer.MarkGraph Hecke Filter OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {I S : Finset (𝓞 K)} {A₀ : BallSupply K}
    {u H N D r d B m l p w k : ℕ}
    {L X R C M α γ θ C₀ T T₀ t E : ℝ} {A : Stage e r}
    {G F : Arcs I (A₀.T (2^u))} {W : EdgeBook e r I (A₀.T (2^u))}
    {f : ↥I → 𝓞 K → ℂ}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "q₂" => ((2^u:ℕ):ℝ)
local notation "vol" => (X/(H:ℝ))^dK

theorem degrees_room {p l : ℕ} (ht : 0 < t) (hd : 4 ≤ (D:ℝ)) (hp : l+1 ≤ p)
    (h : 1 ≤ t*(D:ℝ)^l) : 4 ≤ t*(D:ℝ)^p := by
  have h₀ : 1 ≤ (D:ℝ) := (by norm_num : (1:ℝ) ≤ 4).trans hd
  refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ hp) ht.le))
  rw [pow_succ,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) h

set_option maxHeartbeats 2400000 in
theorem physical_lift {lad : Ladder A.law.scale T k} {V : ℝ}
    (scheme : CostScheme w) (hp : 1 ≤ p) (hl : p*w ≤ l) (hl' : p ≤ l)
    (hc : 0 < C) (ha : 0 < α) (hg : 0 < γ) (hm : 0 < M)
    (hceil : Ceiling K D L X R C M α C₀) (hspace : SpaceBudget e A₀ d u H D p w X α γ)
    (rich : Rich I (A₀.T (2^u)) F f H (2^u) N L X R C θ)
    (joint : Joint F (α*vol) M (γ*vol) (2*primeError (2^u)) (X^terminalPower K m B d))
    (ready : TerminalReady F M (α*vol) q₂ X D B m d l)
    (hs : G ⊆ F) (net : Network G S t) (hlow : 4 ≤ t*(D:ℝ)^p)
    (band : Band e (A₀.T (2^u)) q₂ C₀) (sep : ∃ a : ℕ, A.h = (a:ℝ) ∧ SeparatedCentres I a)
    (ht : 1 ≤ T) (hvalid : W.Valid A G T k)
    (hfit : A.Fits q₂ C₀ (lad.cost 51) (lad.deg 51))
    (prices : Prices A C₀ lad ((D:ℝ)^p))
    (degree : A.d = d) (err : W.ErrorBound G z d E)
    (he : 0 ≤ E) (he' : E ≤ X^m)
    (model : Model A I z V) (book : LocalBook W A G T₀) :
    Outcome A W G S z V T₀ vol (X^terminalPower K m B d) (D^responsePower p l d) := by
  have hd : 1 ≤ (D:ℝ) := (by norm_num : (1:ℝ) ≤ 1000).trans hceil.start
  have hdp := le_self_pow₀ hd (Nat.ne_of_gt hp)
  have hx := hspace.positive
  have hh := hspace.side
  obtain ⟨hcap,hv,hco,hco'⟩ := spectral_volume rich hh hx hc ha hm
  have hy : 0 < vol := by positivity
  exact net.branches (n := rounds X) scheme hs joint ready hl hl' (by exact_mod_cast hd)
    hceil.horizontal hy ha hx (hy.trans_le hv) hcap hm (by positivity)
    hco (hco'.le.trans (hceil.spectral.trans hdp)) (Nat.le_ceil _)
    (hceil.start.trans hdp) (hceil.dimension.trans hdp) hlow hspace.count
    (hspace.volume.trans hv) hspace.bound band sep ht hvalid hfit prices degree err he he'
    hspace.growth model book

end SarnakK.SimLift
