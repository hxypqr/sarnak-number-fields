module

public import SarnakK.SignBridgeLiftAverage

/-!
# Selection with one lower bound and two upper bounds in the same fibre
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

theorem three_tests {P : Type} [Fintype P]
    {Z N q σ α β a b : ℝ} (hZ : 0 < Z) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hn : (Fintype.card P:ℝ) = N) (hσ : 0 ≤ σ)
    (hgap : σ + α/a + β/b < q)
    (f g h : P → ℝ)
    (hf : ∀ x, f x ≤ Z) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (h₁ : q*Z*N ≤ ∑ x, f x) (h₂ : ∑ x, g x ≤ α*Z*N^3)
    (h₃ : ∑ x, h x ≤ β*Z*N^3) :
    ∃ x, σ*Z ≤ f x ∧ g x ≤ a*Z*N^2 ∧ h x ≤ b*Z*N^2 := by
  by_contra! hc
  have hrow (x) : f x ≤ σ*Z + g x/(a*N^2) + h x/(b*N^2) := by
    have hu := div_nonneg (hg x) (by positivity : 0 ≤ a*N^2)
    have hv := div_nonneg (hh x) (by positivity : 0 ≤ b*N^2)
    by_cases hx : σ*Z ≤ f x
    · by_cases hy : g x ≤ a*Z*N^2
      · have hd : Z ≤ h x/(b*N^2) := (le_div_iff₀ (by positivity)).mpr
          (by linarith only [hc x hx hy])
        linarith only [hf x,hd,hu,mul_nonneg hσ hZ.le]
      have hd : Z ≤ g x/(a*N^2) := (le_div_iff₀ (by positivity)).mpr
        (by linarith only [lt_of_not_ge hy])
      linarith only [hf x,hd,hv,mul_nonneg hσ hZ.le]
    linarith only [hu,hv,lt_of_not_ge hx]
  have hu := h₁.trans (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hrow x))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hn,← Finset.sum_div,← Finset.sum_div] at hu
  have ht := hu.trans (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right h₂ (by positivity))) (div_le_div_of_nonneg_right h₃ (by positivity)))
  have h₄ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgap hZ) hN
  exact h₄.not_ge (ht.trans_eq (by field_simp))

end SarnakK.SimLift
