module

public import SarnakK.MarkWaveScaleLaws

/-!
# Input and output dilation of bounded rational coordinate maps

The exponents of the surviving monomials are unchanged, so every
weighted degree inequality is preserved as well.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField MvPolynomial Malcev
open scoped Classical BigOperators

variable {I : Type} {s b t : ℕ} {p : MvPolynomial I ℚ}

def resize (t : ℕ) (f : ℕ → ℕ) (p : MvPolynomial I ℚ) : MvPolynomial I ℚ :=
  ∑ a ∈ p.support, monomial a (adjust t (f (a.sum fun _ j => j)) (p.coeff a))

theorem coeff_resize (t : ℕ) (f : ℕ → ℕ) (p : MvPolynomial I ℚ) (a : I →₀ ℕ) :
    (resize t f p).coeff a = adjust t (f (a.sum fun _ j => j)) (p.coeff a) := by
  rw [resize,coeff_sum,Finset.sum_eq_single a,coeff_monomial,ite_eq_left rfl]
  · intro b _ hb
    rw [coeff_monomial,ite_eq_right hb]
  intro ha
  have hh : p.coeff a = 0 := by simpa [mem_support_iff] using ha
  simp [hh,adjust]

theorem resize_support (t : ℕ) (f : ℕ → ℕ) (p : MvPolynomial I ℚ) :
    (resize t f p).support ⊆ p.support := by
  intro a ha
  rw [mem_support_iff,coeff_resize] at ha
  rw [mem_support_iff]
  intro he
  simp [he,adjust] at ha

theorem resize_weight (t : ℕ) (f : ℕ → ℕ) {w : I → ℕ} :
    weightedTotalDegree w (resize t f p) ≤ weightedTotalDegree w p :=
  Finset.sup_mono (resize_support _ _ _)

theorem resize_size (h : PolySize s b p) (ht : 0 < t) {f : ℕ → ℕ}
    (hf : ∀ j ≤ s, f j ≤ s+1) : PolySize s (dilationCost (s+1) b t) (resize t f p) := by
  have hh (a : I →₀ ℕ) : ((resize t f p).coeff a).num.natAbs ≤ dilationCost (s+1) b t ∧
      ((resize t f p).coeff a).den ≤ dilationCost (s+1) b t := by
    rw [coeff_resize]
    by_cases ha : a ∈ p.support
    · exact adjust_bounds ht (hf _ ((le_totalDegree ha).trans h.degree)) (h.num a) (h.den a)
    have he : p.coeff a = 0 := by simpa [mem_support_iff] using ha
    simpa only [he,show ∀ j, adjust t j 0 = 0 from by simp [adjust]] using
      (adjust_bounds ht (Nat.zero_le (s+1)) (h.num a) (h.den a))
  exact ⟨(totalDegree_le_of_support_subset (resize_support _ _ _)).trans h.degree,
    fun a => (hh a).1,fun a => (hh a).2⟩

theorem eval_input (ht : 0 < t) (p : MvPolynomial I ℚ) (x : I → ℝ) :
    (resize t Nat.succ p).eval₂ (algebraMap ℚ ℝ) x =
      p.eval₂ (algebraMap ℚ ℝ) (fun i => (t:ℝ)*x i) := by
  rw [resize,eval₂_sum,eval₂_eq]
  apply Finset.sum_congr rfl
  intro a _
  have he (q : ℚ) (j) : adjust t (Nat.succ j) q = q*t^j := by
    rw [adjust,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  rw [eval₂_monomial,he]
  simp only [map_mul,map_pow,map_natCast,Finsupp.prod,Finsupp.sum,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,mul_assoc]

theorem eval_output (t : ℕ) (p : MvPolynomial I ℚ) (x : I → ℝ) :
    (resize t (fun _ => 0) p).eval₂ (algebraMap ℚ ℝ) x =
      p.eval₂ (algebraMap ℚ ℝ) x / t := by
  rw [resize,eval₂_sum,eval₂_eq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval₂_monomial]
  simp only [adjust,pow_zero,mul_one,map_div₀,map_natCast,Finsupp.prod,div_mul_eq_mul_div]

end SarnakK.PrimeTransfer.MarkWave
