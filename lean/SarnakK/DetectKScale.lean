module

public import SarnakK.DetectKTail

/-! # The gain of one power of the side length in directional inversion -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators


variable {L j B D W q : ℕ} {x : ℝ} {A : Finset ℕ}

def gainCost (D B W : ℕ) :=
  8*D + 512*D^2*W + 8*D*B + 16*D*(8*D)*W

theorem gain (hD : 0 < D) (hj : 0 < j) (hL : gainCost D B W ≤ L)
    (hq : 0 < q) (hq' : q ≤ B) (hs : A ⊆ Finset.range L) (hA : L ≤ D*A.card)
    (hit : ∀ h ∈ A, Near ((h:ℝ)*(q*x)) (W/(L:ℝ)^j)) :
    Bound L (j+1) (gainCost D B W) x := by
  have hl : 8*D ≤ L := by unfold gainCost at hL; omega
  have hp : 0 < L := by omega
  have hσ : 512*(D:ℝ)^2*(W/(L:ℝ)^j) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    have h : 512*D^2*W ≤ L := by unfold gainCost at hL; omega
    exact_mod_cast h.trans (Nat.le_self_pow hj.ne' L)
  obtain ⟨a,ha,ha',b,hb⟩ := vinogradov hD hl hs hA (by positivity) hσ hit
  refine ⟨a*q,by positivity,(Nat.mul_le_mul ha' hq').trans (by unfold gainCost; omega),b,?_⟩
  have hw : 16*D*a*W ≤ gainCost D B W := by
    refine (Nat.mul_le_mul_right W (Nat.mul_le_mul_left (16*D) ha')).trans ?_
    unfold gainCost
    omega
  rw [Nat.cast_mul,mul_assoc,pow_succ,← div_div,le_div_iff₀ (by positivity),
    mul_comm]
  refine hb.trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
