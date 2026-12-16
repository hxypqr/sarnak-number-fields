module

public import SarnakK.WalkData

/-!
# Joint estimates supply every numerical hypothesis of terminal correction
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


open ArchPeriod Overlap

theorem marked_power_log {a b B J i u H D l : ℕ} {t X : ℝ}
    (hw : MarkedWindow a b B J i u H X) (hD : 2 ≤ D)
    (hpow : D^(1+(l+1)*2+1) ≤ 2^i) (ht : 0 < t) (hl : 1 ≤ t*(D:ℝ)^l) :
    1 ≤ t * Real.log X := by
  have h₁ : (2:ℝ)^i ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans hw.small_upper
  have h₂ : (D:ℝ)^l ≤ (2:ℝ)^i := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < D)
      (by omega : l ≤ 1+(l+1)*2+1)).trans hpow
  exact hl.trans (mul_le_mul_of_nonneg_left (h₂.trans h₁) ht.le)

set_option maxHeartbeats 1800000 in
theorem walk_window (A : BallSupply K) (a b B J : ℕ) (hb : 32 ≤ b)
    {α γ M : ℝ} (ha : 0 < α) (hg : 0 < γ) (hM : 0 < M)
    (m d l : ℕ) :
    let j := terminalPower K m B d
    ∀ᶠ X : ℝ in atTop, ∀ {i u H D : ℕ}, MarkedWindow a b B J i u H X →
      2 ≤ D → orbitLoss d ≤ D → D^(1+(l+1)*2+1) ≤ 2^i →
      ∀ {I S : Finset (𝓞 K)} {G F : Arcs I (A.T (2^u))} {Y C t E : ℝ} {n : ℕ},
        0 < Y → 8*M*C/α ≤ D → (I.card:ℝ) ≤ C*Y → (S.card:ℝ) ≤ X^m →
        G ⊆ F → Network G S t → 1 ≤ t*(D:ℝ)^l →
        Joint F (α*Y) M (γ*Y) (2*primeError (2^u)) (X^j) →
        0 ≤ E → E ≤ X^m → (Real.log X)^2 ≤ (n:ℝ) →
        TerminalData G S t (8*M/(α*Y)/t) (2^u:ℕ) (X^j) E d (D^(1+(l+1)*2)) n := by
  intro j
  filter_upwards [walk_terminal K m B d,window_labels A a b B J hb,
    joint_window_small ha hg a b B J hb,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with X hr hp he hX
  intro i u H D hw hD hd hpow I S G F Y C t E n hY hc hi hs hG h ht hj hE hE' hn
  obtain ⟨ℓ,_,hℓ,hb'⟩ := hr
  have hv := marked_power_log hw hD hpow h.pos ht
  have hU : 0 ≤ 8*M/(α*Y)/t := by have := h.pos; positivity
  have hp' : 0 < ((A.T (2^u)).card:ℝ) := lt_of_lt_of_le (by positivity) (hp hw)
  refine ⟨spread_subset (hj.spread (by positivity) hp' h.pos (he hw hY hv)) hG,hU,
    ⟨ℓ,hℓ hv (hp hw) hs,hb' ?_ ?_ hE hE' hn⟩,?_,marked_denominator A hw (by omega) hD hpow⟩
  · exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=u))
  · exact_mod_cast hw.large_upper
  exact orbit_cost hU (Nat.cast_nonneg _) hd
    (volume_cost ha hY hM h.pos ((Nat.cast_le.mpr (Finset.card_le_card h.subset)).trans hi)
      hc (by positivity) ht)

end SarnakK.SimLift
