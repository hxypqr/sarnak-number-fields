module

public import SarnakK.RowSignPhysical
public import SarnakK.RowSignLocalSetup
public import SarnakK.SignBridgeGraphReindex
public import SarnakK.SignBridgeLiftCost

/-!
# Simultaneous lifting for screened overlap graphs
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

set_option maxHeartbeats 1400000 in
/-- The two terminal exponents m and l can be increased after choosing the local
bounds. This lets several applications share one joint spectral estimate. -/
theorem rich_lift (A₀ : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (hb : 100000000 ≤ b) (r d m₀ l₀ : ℕ) (L β R C M₀ α γ : ℝ) (N : ℕ)
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < C) (hm₀ : 0 < M₀)
    (ha : 0 < α) (hg : 0 < γ) (hN : 0 < N) :
    ∃ m₁ l₁ : ℕ, dK+1 ≤ m₁ ∧ ∀ m l : ℕ, m₁ ≤ m → l₁ ≤ l →
      ∃ n M : ℕ, 0 < n ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X → i+1 ≤ D → D^n ≤ 2^i →
      let v := enlargement β * H
      let Y := (X/(v:ℝ))^dK
      ∀ {I S : Finset (𝓞 K)} {F G : Arcs I (A₀.T (2^u))}
        {f : ↥I → 𝓞 K → ℂ} {θ t : ℝ},
      Rich I (A₀.T (2^u)) F f v (2^u) N L X R C θ →
      Joint F (α*Y) M₀ (γ*Y) (2*primeError (2^u)) (X^terminalPower K m B d) →
      TerminalReady F M₀ (α*Y) (2^u:ℕ) X D B m d l →
      G ⊆ F → Network G S t → 1 ≤ t*(D:ℝ)^l₀ →
      ∀ {A : Stage e r} {W : EdgeBook e r I (A₀.T (2^u))}
        {z : 𝓞 K → MvPolynomial (Fin dK) ℝ} {T₀ : ℝ},
      A.h = (v:ℝ) → A.d = d → A.law.scale ≤ (D:ℝ)^l₀ →
      Model A I z (X^m₀) → LocalBook W A G T₀ → T₀ ≤ (D:ℝ)^l₀ →
      Outcome A W G S z (X^m₀) T₀ Y (X^terminalPower K m B d) (D^M) := by
  obtain ⟨C₀,hC₀,band⟩ := all_bands e
  have existsCost : ∃ w : ℕ, 0 < w ∧ (4*w+1)*20 ≤ b ∧ CostScheme w :=
    ⟨1000000,by decide,le_trans (by decide : (4*1000000+1)*20 ≤ 100000000) hb,cost_scheme⟩
  obtain ⟨w,hw₀,hw₁,scheme⟩ := existsCost
  let j₀ := 2+m₀+l₀
  obtain ⟨k,j,hk,setup⟩ := local_setup e r d j₀
  let p := j₀+k+1
  have hp : 1 ≤ p := by unfold p; omega
  have hpk : k ≤ p := by unfold p; omega
  have hpl : l₀+1 ≤ p := by unfold p j₀; omega
  refine ⟨dK+1+j,p*w,by omega,?_⟩
  intro m l hm hl
  refine ⟨p,responsePower p l d,hp,by unfold responsePower; omega,?_⟩
  filter_upwards [ceiling K a b B J (by omega) L R C M₀ α C₀,
    space_budget e A₀ d a b B J w (enlargement β) hw₁
      (enlargement_pos β) ha hg] with X hconst hsp
  intro i u H D hw hi hpow v Y I S F G f θ t rich joint ready hs net ht
    A W z T₀ hh hd hb₀ model book ht₀
  have hceil := hconst hw hi
  have hspace := hsp hw (by omega : 1 ≤ D) hpow
  have hband := band A₀ (2^u) (by positivity)
  have hD : 2 ≤ (D:ℝ) := (by norm_num : (2:ℝ) ≤ 1000).trans hceil.start
  have h₁ := one_le_two.trans hD
  have h₀ : (D:ℝ) ≤ (D:ℝ)^j₀ := le_self_pow₀ h₁ (by unfold j₀; omega)
  have hₐ := pow_le_pow_right₀ h₁ (show l₀ ≤ j₀ by unfold j₀; omega)
  have hₓ := pow_le_pow_right₀ hceil.one (show m₀ ≤ j₀ by unfold j₀; omega)
  obtain ⟨sep,near,loc⟩ := geometric_setup rich hs hh hN hspace.side hL hR hband
    hceil.one hceil.outer (show 2 ≤ j₀ by unfold j₀; omega)
  obtain ⟨T,lad,hT,valid,err,fits,prices⟩ := setup D _ X C₀ (1+4*C₀*R) _ T₀ hD
    ((pow_le_pow_right₀ h₁ hpk).trans hspace.primes) hspace.outer (hceil.band.trans h₀)
    (le_add_of_nonneg_right (by positivity)) (hceil.near.trans h₀) hₓ (ht₀.trans hₐ)
    hd (hb₀.trans hₐ) (by rw [hh]; exact hspace.room) hband near loc model book
  exact physical_lift scheme hp hl ((Nat.le_mul_of_pos_right p hw₀).trans hl) hc ha hg hm₀ hceil hspace rich joint ready hs
    net (degrees_room net.pos ((by norm_num : (4:ℝ) ≤ 1000).trans hceil.start) hpl ht)
    hband sep hT valid fits (prices.mono (pow_le_pow_right₀ h₁ hpk)) hd err
    (pow_nonneg (zero_le_one.trans hceil.one) _) (pow_le_pow_right₀ hceil.one (by omega)) model book

end SarnakK.SimLift
