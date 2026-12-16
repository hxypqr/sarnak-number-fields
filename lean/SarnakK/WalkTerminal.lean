module

public import SarnakK.WalkBudget
public import SarnakK.WalkProducts
public import SarnakK.WalkRoute

/-!
# A single polynomial conductor exponent valid on every terminal component
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open Filter NumberField PrimeTransfer Hecke ColourMatrix OrbitOrders
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


def columnRank (K : Type) [Field K] [NumberField K] (d : ℕ) : ℕ :=
  ∑ j : Fin d, Fintype.card (Powers (Fin (Module.finrank ℚ K)) (j.val+1))

def terminalPower (K : Type) [Field K] [NumberField K] (m B d : ℕ) : ℕ :=
  walkPower m B d * (2*columnRank K d + 5)

set_option maxHeartbeats 1200000 in
theorem walk_terminal (K : Type) [Field K] [NumberField K] (m B d : ℕ) :
    let j := terminalPower K m B d
    ∀ᶠ X : ℝ in atTop, ∃ ℓ : ℕ, 0 < ℓ ∧
      (∀ {P S : Finset (𝓞 K)} {t : ℝ}, 1 ≤ t * Real.log X →
        (Real.log X)^16 ≤ (P.card:ℝ) → (S.card:ℝ) ≤ X^m →
        Route P S t (X^j) ℓ) ∧
      ∀ {Q E : ℝ} {k : ℕ}, 1 ≤ Q → Q ≤ (Real.log X)^B → 0 ≤ E → E ≤ X^m →
        (Real.log X)^2 ≤ (k:ℝ) → TerminalCost K d ℓ k (Q^(d+1)) (X^j) (X^j) E := by
  intro j
  let R := columnRank K d
  let a := walkPower m B d
  have ha : 0 < a := by unfold a walkPower; omega
  filter_upwards [walk_lengths m,walk_saving (j*5),walk_room,eventually_ge_atTop (3:ℝ),
    eventually_ge_atTop (R:ℝ),eventually_ge_atTop (R.factorial:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((Module.finrank ℚ K):ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (j:ℝ))] with X hl hs hr hX hR hR' h₈ hd hj
  obtain ⟨ℓ,hℓ,hu,hw,hw'⟩ := hl
  have hx : 1 ≤ X := by linarith
  have ht : X ≤ X^a := le_self_pow₀ hx ha.ne'
  refine ⟨ℓ,hℓ,fun ht' hN hS => label_route hx h₈ hd hj ht' hN hS hℓ hu hw,?_⟩
  intro Q E k hq hQ he hE hk
  obtain ⟨hB,hB'⟩ := walk_products (d:=d) hx hq hQ hℓ hw'
  have hj' : X^j = (X^a)^(2*R+5) := pow_mul _ _ _
  rw [hj']
  constructor
  intro i
  have hi : Fintype.card (Powers (Fin (Module.finrank ℚ K)) (i.val+1)) ≤ R :=
    Finset.single_le_sum (f:=fun z : Fin d => Fintype.card
      (Powers (Fin (Module.finrank ℚ K)) (z.val+1))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
  exact walk_budget (hX.trans ht) hi
    ((Nat.cast_le.mpr hi).trans (hR.trans ht))
    ((Nat.cast_le.mpr (Nat.factorial_le hi)).trans (hR'.trans ht))
    ((hr ℓ hu).trans ht) (by positivity) hB he
    (hE.trans (pow_le_pow_right₀ hx (by unfold a walkPower; omega))) hB' (by
      rw [← hj',← pow_mul]
      exact hs _ hk)

end SarnakK.SimLift
