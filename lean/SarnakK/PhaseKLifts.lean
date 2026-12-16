module

public import SarnakK.RowSignRichLift
public import SarnakK.PhaseKSelect

/-!
# Uniform lifting on all subnetworks of a selected packet graph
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
local notation "dK" => Module.finrank ℚ K


/-- Input dimension, degree, ambient height exponent and local cost exponent. -/
structure LiftRequest where
  rank : ℕ
  degree : ℕ
  height : ℕ
  cost : ℕ

/-- The denominator exponent and the loss are chosen before X, the
graph, any subsequent pruning or any choices of local comparisons. -/
structure LiftBudget where
  modulus : ℕ
  loss : ℕ
  pos : 0 < loss

def LiftsOn {I P : Finset (𝓞 K)} (e : Coordinates K) (F : Arcs I P)
    (X : ℝ) (v D B : ℕ) (p : LiftRequest) (b : LiftBudget) : Prop :=
  ∀ {S : Finset (𝓞 K)} {G : Arcs I P} {t : ℝ},
    G ⊆ F → Network G S t → 1 ≤ t*(D:ℝ)^p.cost →
    ∀ {A : Stage e p.rank} {W : EdgeBook e p.rank I P}
      {z : 𝓞 K → MvPolynomial (Fin dK) ℝ} {T₀ : ℝ},
    A.h = (v:ℝ) → A.d = p.degree → A.law.scale ≤ (D:ℝ)^p.cost →
    Model A I z (X^p.height) → LocalBook W A G T₀ → T₀ ≤ (D:ℝ)^p.cost →
    Outcome A W G S z (X^p.height) T₀ ((X/v)^dK)
      (X^terminalPower K b.modulus B p.degree) (D^b.loss)

def AtScale (A₀ : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (L β R C M₀ α γ : ℝ) (N n w : ℕ) (p : LiftRequest) (b₀ : LiftBudget)
    (X : ℝ) : Prop :=
  ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X → i+1 ≤ D → D^n ≤ 2^i →
    let v := enlargement β * H
    let Y := (X/(v:ℝ))^dK
    ∀ {I : Finset (𝓞 K)} {F : Arcs I (A₀.T (2^u))}
      {f : ↥I → 𝓞 K → ℂ} {θ : ℝ},
    Rich I (A₀.T (2^u)) F f v (2^u) N L X R C θ →
    AllTerminal F M₀ α γ (2^u) X Y D B w → LiftsOn e F X v D B p b₀

theorem lift_request (A₀ : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (hb : 100000000 ≤ b) (L β R C M₀ α γ : ℝ) (N : ℕ)
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < C) (hm₀ : 0 < M₀)
    (ha : 0 < α) (hg : 0 < γ) (hN : 0 < N) (p : LiftRequest) :
    ∃ (b₀ : LiftBudget) (n w : ℕ), ∀ᶠ X : ℝ in atTop,
      ∀ n' w', n ≤ n' → w ≤ w' →
      AtScale A₀ e a b B J L β R C M₀ α γ N n' w' p b₀ X := by
  obtain ⟨m,l,hm,h⟩ := rich_lift A₀ e a b B J hb p.rank p.degree p.height p.cost
    L β R C M₀ α γ N hL hR hc hm₀ ha hg hN
  obtain ⟨n,M,_,hM,h'⟩ := h m l le_rfl le_rfl
  refine ⟨⟨m,M,hM⟩,n,m+l+p.degree,?_⟩
  filter_upwards [h'] with X hx
  intro n' w' hn hw i u H D hwindow hi hpow v Y I F f θ hr ht S G t hG hnet hcost
  have hpow' := (Nat.pow_le_pow_right (by omega : 0 < D) hn).trans hpow
  obtain ⟨hj,ht'⟩ := ht m p.degree l hm (by omega) (by omega) (by omega)
  intro A W z T₀ hv hd hc' hm hb' ht₀
  exact hx hwindow hi hpow' hr hj ht' hG hnet hcost hv hd hc' hm hb' ht₀

theorem finite_lifts (A₀ : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (hb : 100000000 ≤ b) (L β R C M₀ α γ : ℝ) (N : ℕ)
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < C) (hm₀ : 0 < M₀)
    (ha : 0 < α) (hg : 0 < γ) (hN : 0 < N)
    {ι : Type} [Fintype ι] (p : ι → LiftRequest) :
    ∃ (b₀ : ι → LiftBudget) (n w : ℕ), ∀ᶠ X : ℝ in atTop,
      ∀ n' w', n ≤ n' → w ≤ w' → ∀ j,
      AtScale A₀ e a b B J L β R C M₀ α γ N n' w' (p j) (b₀ j) X := by
  choose g n w h using fun j => lift_request A₀ e a b B J hb L β R C M₀ α γ N
    hL hR hc hm₀ ha hg hN (p j)
  refine ⟨g,∑ j, n j,∑ j, w j,?_⟩
  filter_upwards [eventually_all.mpr h] with X hx
  intro n' w' hn hw j
  exact hx j n' w' ((Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans hn) ((Finset.single_le_sum (f:=w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hw)

end SarnakK.SimLift
