module

public import SarnakK.PhaseKLifts

/-!
# Choosing all lift losses before the horizontal exclusion exponent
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


def Prepared (e : Coordinates K) (b : ℕ) (p : LiftRequest) (g : LiftBudget) : Prop :=
  ∃ n w : ℕ, ∀ (A₀ : BallSupply K) (a B J : ℕ) (L β R C M₀ α γ : ℝ) (N : ℕ),
    0 < L → 0 < R → 0 < C → 0 < M₀ → 0 < α → 0 < γ → 0 < N →
    ∀ᶠ X : ℝ in atTop, ∀ n' w', n ≤ n' → w ≤ w' →
      AtScale A₀ e a b B J L β R C M₀ α γ N n' w' p g X

set_option maxHeartbeats 2000000 in
theorem prepare_one (e : Coordinates K) {b : ℕ} (hb : 100000000 ≤ b)
    (p₀ : LiftRequest) : ∃ g, Prepared e b p₀ g := by
  obtain ⟨r,d,m₀,l₀⟩ := p₀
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

  let m := dK+1+j
  let l := p*w
  refine ⟨⟨m,responsePower p l d,by unfold responsePower; omega⟩,p,m+d+l,?_⟩
  intro A₀ a B J L β R C M₀ α γ N hL hR hc hm₀ ha hg hN
  filter_upwards [ceiling K a b B J (by omega) L R C M₀ α C₀,
    space_budget e A₀ d a b B J w (enlargement β) hw₁
      (enlargement_pos β) ha hg] with X hconst hsp

  intro n' w' hn hw' i u H D hw hi hpow v Y I F f θ rich ht S G t hs net ht'
    A W z T₀ hh hd hb₀ model book ht₀
  change A.d = d at hd
  have hpow' := (Nat.pow_le_pow_right (by omega : 0 < D) hn).trans hpow
  have hl : p*w ≤ l := le_rfl
  have hm : dK+1+j ≤ m := le_rfl
  obtain ⟨joint,ready⟩ := ht m d l (by omega) (by omega) (by omega) (by omega)
  have hceil := hconst hw hi
  have hspace := hsp hw (by omega : 1 ≤ D) hpow'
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
    net (degrees_room net.pos ((by norm_num : (4:ℝ) ≤ 1000).trans hceil.start) hpl ht')
    hband sep hT valid fits (prices.mono (pow_le_pow_right₀ h₁ hpk)) hd err
    (pow_nonneg (zero_le_one.trans hceil.one) _) (pow_le_pow_right₀ hceil.one (show j ≤ m by omega)) model book


theorem prepare_all (e : Coordinates K) {b : ℕ} (hb : 100000000 ≤ b) :
    ∃ g : LiftRequest → LiftBudget, ∀ p, Prepared e b p (g p) :=
  Classical.axiomOfChoice (prepare_one e hb)

theorem prepared_lifts (A₀ : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (L β R C M₀ α γ : ℝ) (N : ℕ)
    (hL : 0 < L) (hR : 0 < R) (hc : 0 < C) (hm₀ : 0 < M₀)
    (ha : 0 < α) (hg : 0 < γ) (hN : 0 < N)
    {g : LiftRequest → LiftBudget} (hg' : ∀ p, Prepared e b p (g p))
    {ι : Type} [Fintype ι] (p : ι → LiftRequest) :
    ∃ n w : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ n' w', n ≤ n' → w ≤ w' → ∀ j,
      AtScale A₀ e a b B J L β R C M₀ α γ N n' w' (p j) (g (p j)) X := by
  choose n w h using fun j => hg' (p j)
  refine ⟨∑ j, n j,∑ j, w j,?_⟩
  filter_upwards [eventually_all.mpr fun j => h j A₀ a B J L β R C M₀ α γ N
    hL hR hc hm₀ ha hg hN] with X hx
  intro n' w' hn hw j
  exact hx j n' w' ((Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans hn) ((Finset.single_le_sum (f:=w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hw)

end SarnakK.SimLift
