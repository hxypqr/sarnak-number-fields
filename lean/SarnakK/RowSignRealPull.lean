module

public import SarnakK.RowSignMultiplication
public import SarnakK.RaisingBridgeTopCoeff
public import SarnakK.TerminalMatrix

/-!
# Polynomial pullbacks and the sup norm of a homogeneous block
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw ColourMatrix
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

def realPull (e : Coordinates K) (a : 𝓞 K) :
    MvPolynomial J ℝ →ₐ[ℝ] MvPolynomial J ℝ :=
  subst ((multBase e a).map (Int.castRingHom ℝ))

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem realPull_eval (e : Coordinates K) (a : 𝓞 K) (p : MvPolynomial J ℝ) (x : V) :
    eval x (realPull e a p) = eval (timeMul e a x) p := by
  rw [realPull,subst,Horizontal.substitution_eval]
  suffices h : (fun i => eval x (linVars ((multBase e a).map (Int.castRingHom ℝ)) i)) =
      timeMul e a x by rw [h]
  funext i
  rw [← Horizontal.timeVariables_eval e a x i,linVars,Horizontal.timeVariables,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,eval_X,eval_C,eval₂Hom_C]
  change _ = eval₂ _ x (X j) * _
  rw [eval₂_X]
  rfl

theorem realPull_degree (e : Coordinates K) (a : 𝓞 K) (p : MvPolynomial J ℝ) :
    (realPull e a p).totalDegree ≤ p.totalDegree := by
  rw [realPull,subst]
  refine (Horizontal.substitution_degree _ (s := 1) ?_ p).trans (le_of_eq (mul_one _))
  intro i
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X,totalDegree_C]

theorem realPull_block (e : Coordinates K) (a : 𝓞 K) (p : MvPolynomial J ℝ) (d : ℕ) :
    block d (realPull e a p) = applyReal (pullMatrix e d a) (block d p) := by
  rw [realPull,block_subst,applyReal,pullMatrix,symPower_map]

theorem realPull_assemble (e : Coordinates K) (a : 𝓞 K) {d : ℕ} (v : Powers J d → ℝ) :
    realPull e a (assemble v) = assemble (applyReal (pullMatrix e d a) v) := by
  have h : (realPull e a (assemble v)).IsHomogeneous d :=
    subst_homogeneous _ (assemble_homogeneous v)
  conv_rhs => rw [← block_assemble v,← realPull_block,assemble_block]
  exact (homogeneousComponent_eq_self h).symm

variable {σ : Type} [Fintype σ] {d : ℕ}

theorem assemble_bound (v : Powers σ d → ℝ) {x : σ → ℝ} (hx : ‖x‖ ≤ 1) :
    |eval x (assemble v)| ≤ (Fintype.card (Powers σ d):ℝ) * ‖v‖ := by
  rw [assemble,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Powers σ d, ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [eval_monomial,abs_mul,Finsupp.prod,Finset.abs_prod]
      refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) ?_
      · refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _)
          ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm x j).trans hx))
      exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i)
    _ = _ := by simp

theorem block_bound (σ : Type) [Fintype σ] (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ d →
      ∀ H B : ℝ, 0 < H → 0 ≤ B → (∀ x : σ → ℝ, ‖x‖ ≤ H → |eval x p| ≤ B) →
      ‖block d p‖ * H^d ≤ A * B := by
  obtain ⟨A,hA,ha⟩ := Horizontal.polynomial_top_bound σ d
  refine ⟨A,hA,?_⟩
  intro p hp H B hH hB h
  rw [← le_div_iff₀ (by positivity : 0 < H^d)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity : 0 < H^d)]
  exact ha p hp 0 H B hH hB (by simpa [Metric.mem_closedBall] using h) i.val i.property

end SarnakK.SimLift
