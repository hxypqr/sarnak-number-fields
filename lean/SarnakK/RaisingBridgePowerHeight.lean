module

public import SarnakK.RaisingBridgePowerInterpolation
public import SarnakK.RaisingBridgePolyCode

/-!
# Uniform height bounds for the real generator lines

Only the first s positive powers are needed. Their coordinates are
bounded by iterating the group law on a bounded ball, and polynomial
interpolation then controls the flow throughout the real unit interval.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open MvPolynomial Malcev
open scoped Classical

variable {ι : Type} [Fintype ι] {s D : ℕ}

theorem PolySize.support_card {P : MvPolynomial ι ℚ} (h : PolySize s D P) :
    P.support.card ≤ (s+1)^Fintype.card ι := by
  let key (m : ↥P.support) (i : ι) : Fin (s+1) :=
    ⟨m.val i,Nat.lt_succ_of_le ((monomial_le_degreeOf i m.property).trans
      ((degreeOf_le_totalDegree P i).trans h.degree))⟩
  have hi : Function.Injective key := by
    intro m n hmn
    exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun hmn i)))
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective key hi

omit [Fintype ι] in
theorem PolySize.coeff_abs {P : MvPolynomial ι ℚ} (h : PolySize s D P) (m : ι →₀ ℕ) :
    |algebraMap ℚ ℝ (P.coeff m)| ≤ (D:ℝ) := by
  change |((P.coeff m:ℚ):ℝ)| ≤ _
  rw [Rat.cast_def,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (P.coeff m).den by positivity)]
  refine (div_le_self (abs_nonneg _) ?_).trans ?_
  · exact_mod_cast (P.coeff m).den_pos
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h.num m

theorem PolySize.eval_bound {P : MvPolynomial ι ℚ} (h : PolySize s D P)
    {R : ℝ} (hR : 1 ≤ R) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ R) :
    |P.eval₂ (algebraMap ℚ ℝ) x| ≤ (s+1:ℝ)^Fintype.card ι * (D*R^s) := by
  have h₀ := zero_le_one.trans hR
  rw [eval₂_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ P.support, (D:ℝ)*R^s := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [abs_mul,Finset.abs_prod]
      refine mul_le_mul (h.coeff_abs m) ?_ (by positivity) (Nat.cast_nonneg _)
      calc
        _ ≤ ∏ i ∈ m.support, R ^ m i := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx _) _
        _ ≤ _ := by
          rw [Finset.prod_pow_eq_pow_sum]
          exact pow_le_pow_right₀ hR ((le_totalDegree hm).trans h.degree)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.support_card) (by positivity)

namespace PowerPath

def growth (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 + growth s n * s

def sampleCost (s : ℕ) := (Finset.range (s+1)).sup (growth s)

variable {p : Presentation} {M : Realization p}

theorem gen_bound (h : NilSize M s D)
    (hd : 1 ≤ (D:ℝ)) (hd' : (s+1:ℝ)^(p.dim+p.dim) ≤ D)
    (j : Fin p.dim) (n : ℕ) (i : Fin p.dim) :
    |M.law.coord (M.gen j ^ n) i| ≤ (D:ℝ)^(growth s n) := by
  induction n generalizing i with
  | zero => simp [h.identity,growth]
  | succ n ih =>
    let R := (D:ℝ)^(growth s n)
    have hr : 1 ≤ R := one_le_pow₀ hd
    have hv : ∀ i, |Sum.elim (M.law.coord (M.gen j ^ n)) (M.law.coord (M.gen j)) i| ≤ R := by
      rintro (i|i)
      · exact ih i
      simp only [Sum.elim_inr,h.gen,Pi.single_apply]
      split
      · simpa using hr
      simp only [abs_zero]; exact zero_le_one.trans hr
    rw [pow_succ,M.law.mulLaw]
    refine ((h.mul i).eval_bound hr hv).trans ?_
    rw [Fintype.card_sum,Fintype.card_fin,growth,pow_add (D:ℝ),pow_mul,pow_two,mul_assoc (D:ℝ)]
    exact mul_le_mul_of_nonneg_right hd' (by unfold R; positivity)

theorem line_bound (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Presentation} {M : Realization p} {D : ℕ}, NilSize M s D →
      1 ≤ (D:ℝ) → (s+1:ℝ)^(p.dim+p.dim) ≤ D → C ≤ D →
      ∀ j : Fin p.dim, ∀ t : ℝ, |t| ≤ 1 →
      p.L * ‖M.law.coord (line M j t)‖ ≤ (D:ℝ)^(sampleCost s + 2) * |t| := by
  obtain ⟨C,hC,h⟩ := integer_modulus s
  refine ⟨C,hC,?_⟩
  intro p M D hM hd hd' hc j t ht
  let B := (D:ℝ)^(sampleCost s)
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : ‖M.law.coord (line M j t)‖ ≤ C*B*|t| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hh (n : ℕ) (hn : n ≤ s) : |(linePoly (p := p) j i).eval (n:ℝ)| ≤ B := by
      rw [← line_coord M, line_nat _ hM.exactAction]
      exact (gen_bound hM hd hd' j n i).trans (pow_le_pow_right₀ hd
        (Finset.le_sup (f := growth s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))
    have hx := h _ ((line_degree j hM.exactAction i).trans (hM.weight i)) B hB hh t ht
    rw [← line_coord M,← line_coord M,line_zero _ hM.exactAction,hM.identity,
      Pi.zero_apply,sub_zero] at hx
    exact hx
  refine (mul_le_mul hM.lip hm (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hB) (abs_nonneg _)) (Nat.cast_nonneg D)).trans_eq ?_
  unfold B
  rw [pow_add]
  ring

end PowerPath
end SarnakK.PrimeTransfer
