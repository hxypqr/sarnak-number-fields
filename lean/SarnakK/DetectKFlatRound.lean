module

public import SarnakK.DetectKFlat

/-!
# Rounding the constant after integrating a flat gradient

Adjust the integral polynomial by one integer. This preserves the
degree bound. The error on the whole chart ball is bounded by the
integrated gradient error plus a single rounding error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open SimLift MarkGraph Flatten OrdinaryLaw Malcev MvPolynomial

theorem flat_floor (x : ℝ) : ∃ n : ℤ, |(n:ℝ)| ≤ |x|+1 ∧ |x-(n:ℝ)| ≤ 1 := by
  have h : |x-(⌊x⌋:ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  refine ⟨⌊x⌋,?_,h⟩
  calc
    _ = |x-(x-(⌊x⌋:ℝ))| := by rw [sub_sub_cancel]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl h)

theorem realPoly_add_const {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℤ) (x : σ → ℝ) :
    eval x (realPoly (Q+C n)) = eval x (realPoly Q) + n := by
  rw [realPoly,map_add,map_C,map_add,eval_C]
  rfl

set_option maxHeartbeats 800000 in
theorem flat_round
    {e : Coordinates K} {z : 𝓞 K} {T K₀ K₁ U : ℝ}
    {P R : MvPolynomial J ℝ} {s d m : ℕ} {W : J → ℝ} {Q : MvPolynomial J ℤ}
    (hflat : Flat (liftedJet e z T (P-R)) d K₀ K₁ W)
    (hk : 0 ≤ K₁) (hu : 0 ≤ U) (hu' : U ≤ K₀) (hm : 0 < m)
    (hr : C (m:ℝ)*R = realPoly Q) (hq : Q.totalDegree ≤ s) :
    ∃ n : ℤ, |(n:ℝ)| ≤ (m:ℝ)*|eval (rawTime e z) (P-R)|+1 ∧
      (Q + C n).totalDegree ≤ s ∧
      ∀ u : J → ℝ, ‖u‖ ≤ U →
        |(m:ℝ)*eval (chartTime e z T u) P - eval (chartTime e z T u) (realPoly (Q + C n)) -
          ∑ j, ((m:ℝ)/(2*Real.pi) * W j)*u j| ≤ (m:ℝ)*dK*K₁*U+1 := by
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h0 : chartTime e z T 0 = rawTime e z := by
    rw [chartTime,smul_zero,expValue_zero,mul_one]
    exact (arch_time_coordinates e).choose_spec _
  let a := eval (rawTime e z) (P-R)
  obtain ⟨n,hn,he⟩ := flat_floor ((m:ℝ)*a)
  rw [abs_mul,abs_of_nonneg ((Nat.cast_pos.mpr hm).le : (0:ℝ) ≤ m)] at hn
  refine ⟨n,hn,(totalDegree_add _ _).trans (max_le hq (by rw [totalDegree_C]; exact Nat.zero_le _)),?_⟩
  intro u hv
  have hi := hflat.integrate hk (gradientJet_gradient (liftedPhase_smooth e z T (P-R)))
    (show ‖(0 : J → ℝ)‖ ≤ K₀ by rw [norm_zero]; exact hu.trans hu') (hv.trans hu')
  simp only [liftedPhase,h0,Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,
    Fintype.card_fin] at hi
  have hh :
      (m:ℝ)*eval (chartTime e z T u) P - eval (chartTime e z T u) (realPoly (Q + C n)) -
        (∑ j, ((m:ℝ)/(2*Real.pi) * W j)*u j) =
      (m:ℝ)/(2*Real.pi) *
        ((2*Real.pi*eval (chartTime e z T u) (P-R) - ∑ j, W j * u j) - 2*Real.pi*a) +
      ((m:ℝ)*a - n) := by
    rw [realPoly_add_const,← hr,map_mul,eval_C,map_sub]
    simp only [mul_assoc,← Finset.mul_sum]
    field_simp
    ring
  rw [hh]
  refine (abs_add_le _ _).trans (add_le_add ?_ he)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)/(2*Real.pi))]
  refine (mul_le_mul (div_le_self (Nat.cast_nonneg _) hπ) hi (abs_nonneg _)
    (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

end SarnakK.PrimeTransfer.ArchPeriod
