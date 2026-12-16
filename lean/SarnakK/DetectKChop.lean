module

public import SarnakK.DetectKSubcube

/-! # Choosing the spacing budget and the side of the averaging subcube -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


def chopCost (ℓ s : ℕ) := 2+1+(ℓ+timeCost s)+periodCost s

variable {q ℓ N : ℕ}

theorem chop (hb : 2 ≤ B) (hq : q ≤ B^periodCost s)
    (hL : B^chopCost ℓ s ≤ L) :
    ∃ N : ℕ, 0 < N ∧ q*N < L ∧ L ≤ B^(chopCost ℓ s+1)*N ∧
      ((ℓ:ℝ)*((q*N:ℕ)/L) ≤ (4*(B:ℝ))⁻¹) ∧
      (B:ℝ)^timeCost s * ((q*N:ℕ)/L) ≤ (4*(B:ℝ))⁻¹ := by
  let D := B^chopCost ℓ s
  let N := L/D
  have hp : 0 < B := by omega
  have hd : 0 < D := by unfold D; positivity
  have hn : 0 < N := Nat.div_pos hL hd
  have hl := hd.trans_le hL
  have h₁ : L ≤ B^(chopCost ℓ s+1)*N := by
    have h : L < D*(N+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self N)
    rw [pow_succ,mul_assoc]
    exact h.le.trans (Nat.mul_le_mul_left D ((by omega : N+1 ≤ 2*N).trans
      (Nat.mul_le_mul_right _ hb)))
  have h₂ (W : ℕ) (hw : W ≤ B^(ℓ+timeCost s)) : 4*B*W*(q*N) ≤ L := by
    have h' : 4 ≤ B^2 := by nlinarith
    rw [← mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (Nat.mul_div_le L D)
    unfold D chopCost
    rw [pow_add B (2+1+_) _,pow_add B (2+1) _,pow_succ B 2]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h') hw) hq
  have h₃ (W : ℕ) (hw : W ≤ B^(ℓ+timeCost s)) :
      (W:ℝ)*((q*N:ℕ)/L) ≤ (4*(B:ℝ))⁻¹ := by
    rw [← mul_div_assoc,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,mul_comm _ (4*(B:ℝ)),← mul_assoc]
    exact_mod_cast h₂ W hw
  have h₄ : q*N < L := by
    have ht := h₂ 1 (one_le_pow₀ hp)
    have ht' := Nat.mul_le_mul_right (q*N) hb
    rw [mul_one,mul_assoc] at ht
    omega
  refine ⟨N,hn,h₄,h₁,h₃ ℓ ((exp_dom hb _).trans
    (Nat.pow_le_pow_right hp (Nat.le_add_right _ _))),?_⟩
  simpa only [Nat.cast_pow] using h₃ (B^timeCost s) (Nat.pow_le_pow_right hp (Nat.le_add_left _ _))

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
