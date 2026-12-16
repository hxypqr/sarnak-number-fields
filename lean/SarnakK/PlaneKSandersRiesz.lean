module

public import SarnakK.PlaneKSandersWeight

/-!
# Spectral support and normalization after a Riesz factor
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

def freq (R : G → ℝ) := coefficient (fun x => (R x:ℂ))

theorem freq_zero (R : G → ℝ) : freq R 0 = ((𝔼 x, R x:ℝ):ℂ) := by
  simp only [freq,coefficient,AddChar.zero_apply,mul_one,mean_cast]

theorem freq_neg (R : G → ℝ) (χ : AddChar G ℂ) : freq R (-χ) = conj (freq R χ) := by
  simp only [freq,coefficient,Fintype.expect_eq_sum_div_card,map_div₀,map_sum,
    map_mul,map_natCast,Complex.conj_ofReal,AddChar.neg_apply,AddChar.map_neg_eq_conj]

def update (R : G → ℝ) (T : Finset G) (χ : AddChar G ℂ) (x : G) :=
  R x * (1+wave T χ x/16)

theorem freq_update (R : G → ℝ) (T : Finset G) (χ ψ : AddChar G ℂ) :
    freq (update R T χ) ψ = freq R ψ +
      (conj (moment T χ)*freq R (ψ+χ) + moment T χ * freq R (ψ-χ))/32 := by
  have h (x : G) : (update R T χ x:ℂ)*ψ x = (R x:ℂ)*ψ x +
      (conj (moment T χ)*((R x:ℂ)*(ψ+χ) x) + moment T χ*((R x:ℂ)*(ψ-χ) x))/32 := by
    simp only [update,wave,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_div,Complex.ofReal_ofNat,Complex.re_eq_add_conj,map_mul,
      starRingEnd_self_apply,AddChar.add_apply,AddChar.sub_apply,AddChar.map_neg_eq_conj]
    ring
  simp only [freq,coefficient,h,Finset.expect_add_distrib,← Finset.expect_div,
    ← Finset.mul_expect]

theorem update_mean (T : Finset G) {R : G → ℝ} {χ : AddChar G ℂ}
    (hχ : freq R χ = 0) : (𝔼 x, update R T χ x) = 𝔼 x, R x := by
  apply Complex.ofReal_injective
  rw [← freq_zero,← freq_zero,freq_update,zero_add,zero_sub,freq_neg,hχ]
  simp

theorem update_exp [Nonempty T] {R V : G → ℝ} (hv : ∀ x, exp (V x) ≤ R x)
    (χ : AddChar G ℂ) (x : G) :
    exp (V x + reward T χ x) ≤ update R T χ x := by
  rw [exp_add]
  exact mul_le_mul (hv x) (reward_exp χ x) (exp_pos _).le ((exp_pos _).le.trans (hv x))

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
