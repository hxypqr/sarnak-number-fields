module

public import SarnakK.RaisingBridgeVerticalChart
public import SarnakK.RaisingBridgeGridForm
public import SarnakK.RaisingBridgeKernelConjugate

/-!
# A rational parametrization of the central line

Sample the real powers of a lattice element on the integers. The
bounded integral samples yield a polynomial height estimate and
a clearing denominator for the entire line.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open Malcev MarkWave
open scoped Classical

open PowerPath MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r : ℕ}


namespace KernelGrowth

theorem Good.inverse (h : Good M s D) {x : M.G} {k : ℕ}
    (hx : ‖M.law.coord x‖ ≤ (D:ℝ)^k) : ‖M.law.coord x⁻¹‖ ≤ (D:ℝ)^pairExp s k := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [M.law.invLaw]
  exact (polynomial_size (h.size.inv i)
    (by simp : Fintype.card (Fin p.dim) ≤ p.dim+p.dim) (one_le_pow₀ h.one) hx).trans h.pair

def coordOrder (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => pairExp s (coordOrder s n)

theorem coordOrder_pos (s n : ℕ) : 1 ≤ coordOrder s n := by
  cases n <;> simp only [coordOrder,pairExp] <;> omega

def curveHeight (s : ℕ) := (Finset.range (s+1)).sup (coordOrder s)

theorem Good.power_size (h : Good M s D) {x : M.G} (hx : ‖M.law.coord x‖ ≤ D)
    {m : ℕ} (hm : m ≤ s) : ‖M.law.coord (x^m)‖ ≤ (D:ℝ)^curveHeight s := by
  suffices hi : ∀ n : ℕ, ‖M.law.coord (x^n)‖ ≤ (D:ℝ)^coordOrder s n from
    (hi m).trans (pow_le_pow_right₀ h.one (Finset.le_sup (f := coordOrder s)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))
  intro n
  induction n with
  | zero => simp [h.size.identity,coordOrder]
  | succ n ih =>
    rw [pow_succ,coordOrder]
    exact h.product ih (hx.trans (le_self_pow₀ h.one (Nat.ne_zero_of_lt (coordOrder_pos s n))))

end KernelGrowth

namespace VerticalLine
open KernelGrowth MvPolynomial

structure RationalCurve (c : VerticalLine M s D) where
  P : Fin p.dim → MvPolynomial Unit ℚ
  size : ∀ i, PolySize s (D^(curveHeight s + 1)) (P i)
  eval : ∀ t i, M.law.coord (c.line.z t) i = (P i).eval₂ (algebraMap ℚ ℝ) (fun _ => t)

theorem rational (c : VerticalLine M s D) (h : Good M s D)
    (hc : (integer_height Unit s).choose ≤ D) :
    Nonempty (RationalCurve c) := by
  have hd : 0 < D := le_trans (by decide) h.two
  have hg (i : Fin p.dim) (x : Unit → ℝ) (hx : ∀ j, ∃ n : ℕ, n ≤ s ∧ x j = n) :
      ∃ z : ℤ, eval x (unitPoly (c.flow.P i)) = z ∧ |(z:ℝ)| ≤ (↑(D^curveHeight s):ℝ) := by
    obtain ⟨n,hn,he⟩ := hx ()
    have he' : x = fun _ => (n:ℝ) := by funext j; cases j; exact he
    obtain ⟨z,hz⟩ := (c.size.integral _).mp (M.lattice.pow_mem c.integral n) i
    rw [he',unitPoly_eval,← c.flow.coord,c.flow.nat]
    refine ⟨z,hz,?_⟩
    rw [← hz,← Real.norm_eq_abs,Nat.cast_pow]
    exact (norm_le_pi_norm _ _).trans (h.power_size c.small hn)
  choose Q hQ he using fun i => integer_grid_rational Unit s _
    ((unitPoly_degree _).trans ((c.flow.degree i).trans (c.size.weight i)))
    (D^curveHeight s) (one_le_pow₀ hd) (hg i)
  refine ⟨Q,fun i => (hQ i).mono le_rfl ?_,?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_right _ hc
  intro t i
  change M.law.coord (c.flow.z t) i = _
  rw [← he,unitPoly_eval,c.flow.coord]

namespace RationalCurve
variable {c : VerticalLine M s D} (q : RationalCurve c)

def denominator := ∏ i, PolySize.denominator (q.P i)

theorem pos : 0 < q.denominator := Finset.prod_pos fun _ _ => PolySize.denominator_pos _

theorem dvd (i) (m) (hm : m ∈ (q.P i).support) :
    ((q.P i).coeff m).den ∣ q.denominator :=
  (Finset.dvd_prod_of_mem (fun a => ((q.P i).coeff a).den) hm).trans
    (Finset.dvd_prod_of_mem (fun i => PolySize.denominator (q.P i)) (Finset.mem_univ i))

def denDegree (r s : ℕ) := (curveHeight s + 1) * (s+1) * r

theorem bound (hd : 0 < D) : q.denominator ≤ D^(denDegree p.dim s) := by
  unfold denominator
  calc
    _ ≤ ∏ _ : Fin p.dim, (D^(curveHeight s+1))^(s+1) := Finset.prod_le_prod fun i _ => by
      simpa using (q.size i).denominator_bound (pow_pos hd _)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,denDegree,pow_mul D _ p.dim,
        pow_mul]

theorem size_at (q : RationalCurve c) (h : Good M s D) {t : ℝ} {k : ℕ} (ht : |t| ≤ (D:ℝ)^k) :
    ‖M.law.coord (c.line.z t)‖ ≤ (D:ℝ)^(1+(curveHeight s+1)+k*s) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,q.eval]
  refine ((q.size i).eval_bound (one_le_pow₀ h.one) (fun _ => ht)).trans ?_
  rw [Fintype.card_unit,pow_one,Nat.cast_pow,pow_add (D:ℝ) _ (k*s),pow_mul,
    pow_add (D:ℝ) 1,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree) (by positivity)

end RationalCurve
end VerticalLine
end SarnakK.PrimeTransfer
