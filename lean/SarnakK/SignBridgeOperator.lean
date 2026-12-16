module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite bands of signed dilations

The signs and all volume factors belong to each individual map.
Only its adjoint is needed to transfer a pairing. Averaging the
squared pullback norms defines the marked energy. Jensen then
controls the pullback of an approximation error as well.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent
open scoped Classical

structure DilationBand (ι E : Type) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  pull : ι → E →ₗ[ℝ] E
  push : ι → E → E
  dual : ∀ i x y, inner ℝ x (pull i y) = inner ℝ (push i x) y

namespace DilationBand
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : DilationBand ι E)

def mean (f : ι → E) := ∑ i, P.w i • f i

def lower (x : E) := P.mean (fun i => P.pull i x)

def upper (x : E) := P.mean (fun i => P.push i x)

def energy (x : E) := ∑ i, P.w i * ‖P.pull i x‖^2

/-- Only the norm of this vector is used in the descent. -/
def energyVector (x : E) := (Real.sqrt (P.energy x) / ‖x‖) • x

theorem slice (x y : E) : inner ℝ x (P.lower y) = inner ℝ (P.upper x) y := by
  simp only [lower,upper,mean,inner_sum,sum_inner,real_inner_smul_left,
    real_inner_smul_right,P.dual]

theorem lower_sub (x y : E) : P.lower (x-y) = P.lower x - P.lower y := by
  simp only [lower,mean,map_sub,smul_sub,Finset.sum_sub_distrib]

theorem energy_nonneg (x : E) : 0 ≤ P.energy x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)

theorem energyVector_norm (x : E) : ‖P.energyVector x‖^2 = P.energy x := by
  by_cases hx : x = 0
  · simp [hx,energyVector,energy]
  have hn := (norm_pos_iff.mpr hx).ne'
  rw [energyVector,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,
    Real.sq_sqrt (P.energy_nonneg x),div_mul_cancel₀ _ (pow_ne_zero 2 hn)]

theorem jensen (x : E) : ‖P.lower x‖^2 ≤ P.energy x := by
  have h₀ : 0 ≤ ∑ i, P.w i * ‖P.pull i x - P.lower x‖^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)
  have h₁ : ∑ i, P.w i * inner ℝ (P.pull i x) (P.lower x) = ‖P.lower x‖^2 := by
    simp only [← real_inner_smul_left,← sum_inner]
    exact real_inner_self_eq_norm_sq _
  simp only [norm_sub_sq_real,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at h₀
  simp only [mul_left_comm (P.w _) 2,← Finset.mul_sum,h₁,← Finset.sum_mul,P.mass] at h₀
  unfold energy
  linarith only [h₀]

theorem approx_pair {a c d : E} {L τ ε : ℝ}
    (hτ : 0 < τ) (hbudget : 2*L*τ ≤ ε) (ha : ‖a‖ ≤ L)
    (happrox : ‖d-c‖ ≤ τ) (hlabel : |P.energy (d-c) - ‖d-c‖^2| ≤ τ^2) :
    |inner ℝ (P.upper a) d - inner ℝ (P.upper a) c| ≤ ε := by
  have hu : ‖P.lower (d-c)‖ ≤ 2 * τ := by
    by_contra! h
    have hl := mul_self_lt_mul_self (by positivity : 0 ≤ 2*τ) h
    linarith only [hl,P.jensen (d-c),(abs_le.mp hlabel).2,
      pow_le_pow_left₀ (norm_nonneg _) happrox 2,sq_nonneg τ]
  rw [← inner_sub_right,← P.slice]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha)).trans ?_
  linarith only [hbudget]

def diagonal (f : ι → E) := ∑ i, P.w i ^ 2 * ‖f i‖^2

def mixed (f : ι → E) :=
  ∑ i, ∑ j, if i = j then 0 else P.w i * P.w j * inner ℝ (f i) (f j)

theorem split (f : ι → E) : ‖P.mean f‖^2 = P.mixed f + P.diagonal f := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [mean,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    mixed,diagonal,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : P.w i ^ 2 * ‖f i‖ ^ 2 =
      ∑ j, if i = j then P.w i ^ 2 * ‖f i‖ ^ 2 else 0 := by simp
  rw [h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,real_inner_self_eq_norm_sq]
    ring
  · rw [ite_eq_right hij,ite_eq_right hij,real_inner_comm]
    ring

theorem diagonal_bound (f : ι → E) {w G : ℝ}
    (hw : ∀ i, P.w i ≤ w) (hf : ∀ i, ‖f i‖^2 ≤ G) :
    0 ≤ P.diagonal f ∧ P.diagonal f ≤ w * G := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  calc
    _ ≤ ∑ i, P.w i * (w * G) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hw i) (hf i) (sq_nonneg _)
        ((P.nonneg i).trans (hw i))) (P.nonneg i)
    _ = _ := by rw [← Finset.sum_mul,P.mass,one_mul]

/-- Off the diagonal the two distinct dilation slices are interchanged.
No estimate of the diagonal of the pushed tests is needed. -/
theorem model {a : E} {g : ι → E} {w G ε : ℝ}
    (hs : ∀ i j, i ≠ j → inner ℝ (P.push i a) (P.push j a) =
      inner ℝ (P.pull j a) (P.pull i a))
    (hw : ∀ i, P.w i ≤ w) (hf : ∀ i, ‖P.pull i a‖^2 ≤ G)
    (hg : ∀ i, ‖g i‖^2 ≤ G)
    (hpair : |P.mixed g - P.mixed (fun i => P.push i a)| + w * G ≤ ε) :
    |‖P.mean g‖^2 - ‖P.lower a‖^2| ≤ ε := by
  have he : P.mixed (fun i => P.push i a) = P.mixed (fun i => P.pull i a) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij,ite_eq_left hij]
    · rw [ite_eq_right hij,ite_eq_right hij,hs i j hij,real_inner_comm]
  rw [he] at hpair
  have h₁ := P.diagonal_bound (fun i => P.pull i a) hw hf
  have h₂ := P.diagonal_bound g hw hg
  rw [lower,P.split,P.split]
  exact abs_le.mpr (by
    constructor <;> linarith only [hpair,h₁.1,h₁.2,h₂.1,h₂.2,
      le_abs_self (P.mixed g - P.mixed (fun i => P.pull i a)),
      neg_le_abs (P.mixed g - P.mixed (fun i => P.pull i a))])

end DilationBand
end SarnakK.WeightedDescent
