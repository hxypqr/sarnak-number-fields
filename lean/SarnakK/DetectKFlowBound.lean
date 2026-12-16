module

public import SarnakK.DetectKVelocity

/-! # Uniform coordinate bounds on bounded portions of rational flows -/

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


variable {x : X.G} {u v : ℝ}

def flowCost (s : ℕ) := 1 + (speedCost s + (1+s))

theorem Control.flow_pair (h : Control A B) (hx : ShortVector B (X.coord x))
    (hu : |u| ≤ B) (hv : |v| ≤ B) :
    ‖X.coord (A.flow x u)‖ ≤ (B^flowCost s:ℕ) ∧
      ‖X.coord (A.flow x u)-X.coord (A.flow x v)‖ ≤ (B^flowCost s:ℕ)*|u-v| := by
  obtain ⟨_,_,_,hh⟩ := h.coefficients hx
  have hR := h.one
  have hp : PairBound B |u-v| 1 u v := by
    constructor
    · rw [pow_one,Real.norm_eq_abs]; exact hu
    · rw [pow_one,Real.norm_eq_abs]; exact hv
    rw [Nat.cast_one,pow_one,one_mul,Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hR
  have he : (B^flowCost s:ℕ) =
      (B:ℝ)*((B^speedCost s:ℕ)*((B:ℝ)*B^s)) := by
    unfold flowCost
    push_cast
    rw [pow_add,pow_add,pow_add,pow_one]
  have hl : (s+1:ℕ) ≤ (B:ℝ) := Nat.cast_le.mpr h.degree
  have hm (i : X.I) (z : ℝ) :
      X.coord (A.flow x z) i = ∑ j ∈ Finset.range (s+1), (A.powerPoly x i).coeff j*z^j := by
    rw [A.flow_coord,eval_range ((A.power_degree x i).trans (A.bound i))]
  rw [he]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [hm,Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ht (j) (hj : j ∈ Finset.range (s+1)) :
        |(A.powerPoly x i).coeff j * u^j| ≤ (B^speedCost s:ℕ)*((B:ℝ)*B^s) := by
      have h' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [abs_mul,abs_pow]
      exact mul_le_mul (hh i j h').1 (((pow_le_pow_left₀ (abs_nonneg _) hu j).trans
        (pow_le_pow_right₀ hR h')).trans (le_mul_of_one_le_left (by positivity) hR))
          (by positivity) (by positivity)
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply,hm,hm,← Finset.sum_sub_distrib,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (j) (hj : j ∈ Finset.range (s+1)) :
      |(A.powerPoly x i).coeff j*u^j-(A.powerPoly x i).coeff j*v^j| ≤
        (B^speedCost s:ℕ)*((B:ℝ)*B^s*|u-v|) := by
    have h' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hd := ((hp.pow j).raise hR (abs_nonneg _) h').diff
    rw [Real.norm_eq_abs] at hd
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (hh i j h').1 (hd.trans (by
      have : (s:ℝ) ≤ B := Nat.cast_le.mpr (Nat.le_of_succ_le h.degree)
      gcongr)) (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum ht).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
