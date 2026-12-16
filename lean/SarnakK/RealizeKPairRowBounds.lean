module

public import SarnakK.RealizeKPairLinear

/-!
# Polynomiality and local Lipschitz bounds for logarithmic rows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev GraphLie SimLift KernelGrowth MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p : Presentation} {M : Realization p}
    {s D A q r a b : ℕ} {h : NilSize M s D} {f : M.G → ℝ}

theorem abs_of_multiple {m : ℕ} {x y : ℝ} (hm : 0 < m) (h : |m * x| ≤ y) : |x| ≤ y := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm)) h

theorem sum_bound {I : Type} {S : Finset I} (hc : S.card ≤ D) {g : I → ℝ}
    (hg : ∀ i ∈ S, |g i| ≤ (D:ℝ)^b) : |∑ i ∈ S, g i| ≤ (D:ℝ)^(b+1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hg).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem log_bound (h : Good M s D) (ht : sampleThreshold s ≤ D)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ 1) (i : Fin p.dim) :
    |logarithm h.size x i| ≤ (D:ℝ)^logPower s := by
  apply abs_of_multiple (sampleDen_pos s)
  rw [log_formula h.size,Lifting.Interpolation.blend,Finset.mul_sum]
  refine sum_bound (by rw [Finset.card_range]; exact h.degree) ?_
  intro n hn
  have hs : ‖M.law.coord (x^(n+1))‖ ≤ (D:ℝ)^pairExp s (curveHeight s) := by
    rw [pow_succ]
    exact h.product (h.power_size (hx.trans h.one) (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      (hx.trans (one_le_pow₀ h.one))
  have hc : (sampleWeight s n).natAbs ≤ D :=
    (Finset.le_sup (f := fun l => (sampleWeight s l).natAbs) hn).trans ht
  rw [mul_left_comm,← sample_clear s n hn,abs_mul,pow_succ (D:ℝ) (pairExp s (curveHeight s))]
  exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ _).trans hs))
    (by rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast hc) (abs_nonneg _) (by positivity)

theorem RowAt.polynomial (e : Coordinates K) (hf : RowAt h q A f) (hq : 0 < q) :
    ∃ P : MvPolynomial (Fin p.dim) ℝ, P.totalDegree ≤ s ∧ ∀ x, f x = eval (M.law.coord x) P := by
  obtain ⟨z,_,he⟩ := hf
  choose Q hQ he' using log_polynomial e h
  refine ⟨∑ i, C ((q:ℝ)⁻¹ * z i) * Q i,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact hQ _
  intro x
  rw [← inv_mul_cancel_left₀ (by exact_mod_cast hq.ne' : (q:ℝ) ≠ 0) (f x),he]
  simp only [he',Finset.mul_sum,map_sum,map_mul,eval_C,mul_assoc]

def rowPower (s a : ℕ) := a + logPower s + 1

theorem RowAt.bound (hf : RowAt h q (D^a) f) (hq : 0 < q) (hd : Ready p.dim s D)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ 1) : |f x| ≤ (D:ℝ)^rowPower s a := by
  obtain ⟨z,hz,he⟩ := hf
  apply abs_of_multiple hq
  rw [he]
  refine sum_bound (by simpa using hd.dim) ?_
  intro i _
  rw [abs_mul,pow_add]
  exact mul_le_mul (by rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast hz i)
    (log_bound ⟨h,hd.two,hd.degree,hd.card⟩ hd.threshold hx i) (abs_nonneg _) (by positivity)

theorem RowAt.zero (hf : RowAt h q A f) (hq : 0 < q) : f 1 = 0 := by
  obtain ⟨z,_,he⟩ := hf
  have h₀ := he 1
  simp only [log_one,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr hq.ne')

theorem RowAt.small (e : Coordinates K) (hf : RowAt h q (D^a) f) (hq : 0 < q)
    (hd : Ready p.dim s D) (hu : unitFactor p.dim s ≤ D)
    {x : M.G} (hx : ‖M.law.coord x‖ ≤ 1) :
    |f x| ≤ (D:ℝ)^(rowPower s a+1) * ‖M.law.coord x‖ := by
  obtain ⟨P,hP,he⟩ := hf.polynomial e hq
  have hb (v : Space p.dim) (hv : ‖v‖ ≤ 1) : |eval v P| ≤ (D:ℝ)^rowPower s a := by
    simpa only [he,Equiv.apply_symm_apply] using
      hf.bound hq hd (x := M.law.coord.symm v) (by simpa using hv)
  have h₁ : ‖M.law.coord 1‖ ≤ 1 := by rw [h.identity,norm_zero]; exact zero_le_one
  have hl := (Horizontal.unit_polynomial_lip (Fin p.dim) s).choose_spec.2
    P hP _ (by positivity) hb _ _ hx h₁
  rw [← he,← he,hf.zero hq,h.identity,sub_zero,sub_zero] at hl
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end SarnakK.PrimeTransfer.MarkWave.NilPair
