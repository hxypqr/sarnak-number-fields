module

public import SarnakK.CharBridgeRecShift

/-! # Sharp linear recurrence via all short dilates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

def cost (Q : ℕ) : ℕ := 4*Q*Q.factorial

theorem cost_ge {Q : ℕ} : Q ≤ cost Q := by
  unfold cost
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

theorem linear_hit {R Q : ℕ} {S : Finset (𝓞 K)} {t : 𝓞 K} {ε : ℝ}
    (hQ : 0 < Q) (hR : cost Q ≤ R) (hε : 6 * (Q.factorial:ℝ) * ε < 1)
    (hs : S ⊆ centredBox e R)
    (hcard : 2^dK * (centredBox e R).card ≤ Q * S.card)
    (ht : ∀ i, (e t i).natAbs ≤ 1)
    (F : 𝓞 K →+ ℝ) (hF : ∀ x ∈ S, Near (F x) ε) :
    Near (Q.factorial * F t) ((cost Q:ℝ) * ε / R) := by
  have hQR := cost_ge.trans hR
  have hp : 0 < R := hQ.trans_le hQR
  let L := R/Q
  have hL : 0 < L := Nat.div_pos hQR hQ
  have hs' (k : ℕ) (hk : k ≤ L) :
      Near (k * (Q.factorial * F t)) (Q.factorial * (ε+ε)) := by
    obtain ⟨d,hd,hd',x,hx,hy⟩ := shift_pair hs hcard ht k ((Nat.le_div_iff_mul_le hQ).mp hk)
    have h := (hF _ hy).sub (hF _ hx)
    rw [map_add,add_sub_cancel_left,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at h
    rw [mul_left_comm]
    exact h.factorial hd hd'
  obtain ⟨z,hz⟩ := Near.multiples hL (by linarith) hs'
  have hLR : (R:ℝ) ≤ 2 * Q * L := by
    have h₁ := Nat.lt_mul_div_succ R hQ
    have h₂ : Q * (R/Q + 1) ≤ 2*Q*L := by
      rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by change L+1 ≤ _; omega)
    exact_mod_cast h₁.le.trans h₂
  refine ⟨z, (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  calc
    _ ≤ 2 * Q * L * |(Q.factorial:ℝ)*F t-z| :=
      mul_le_mul_of_nonneg_right hLR (abs_nonneg _)
    _ ≤ 2 * Q * (Q.factorial * (ε+ε)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by simp only [cost,Nat.cast_mul,Nat.cast_ofNat]; ring

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport