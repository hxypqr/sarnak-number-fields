module

public import SarnakK.RaisingBridgeEnlarge
public import SarnakK.RowSignOutcome
public import SarnakK.PlaneKCorrected

/-!
# Extending a polynomial estimate on the preimage of a time window
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift OrdinaryLaw MvPolynomial Horizontal

theorem polynomial_linear {ι : Type} [Fintype ι]
    (P : MvPolynomial ι ℝ) (F : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ∃ Q : MvPolynomial ι ℝ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, eval x Q = eval (F x) P := by
  let b := Pi.basisFun ℝ ι
  let v := fun i => ∑ j, X j * C (F (b j) i)
  have hv (i) : (v i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul ..).trans (by simp)
  refine ⟨bind₁ v P,(substitution_degree v hv P).trans (by simp),?_⟩
  intro x
  rw [substitution_eval]
  suffices (fun i => eval x (v i)) = F x by rw [this]
  funext i
  have he := congrArg (fun y => F y i) (b.sum_repr x)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  simpa only [v,map_sum,map_mul,eval_X,eval_C,b,Pi.basisFun_repr] using he

theorem enlarge_time_bound (e : Coordinates K) (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {q x : 𝓞 K}, q ≠ 0 → ∀ {H B : ℝ}, 0 < H → 0 ≤ B →
      ∀ P : MvPolynomial J ℝ, P.totalDegree ≤ s →
      (∀ t, ‖timeMul e q t - rawTime e x‖ ≤ H → |eval t P| ≤ B) →
      ∀ r : ℝ, 1 ≤ r → ∀ t, ‖timeMul e q t - rawTime e x‖ ≤ r*H →
        |eval t P| ≤ A*B*r^s := by
  obtain ⟨A,ha,h⟩ := polynomial_enlarge J s
  refine ⟨A,ha,?_⟩
  intro q x hq H B hH hB P hd hp r hr t ht
  let F := timeMulEquiv e hq
  obtain ⟨Q,hQ,he⟩ := polynomial_linear P F.symm.toLinearEquiv.toLinearMap
  change ∀ u, eval u Q = eval (F.symm u) P at he
  have hb (u : J → ℝ) (hu : u ∈ Metric.closedBall (rawTime e x) H) : |eval u Q| ≤ B := by
    rw [he]
    apply hp
    change ‖F (F.symm u)-_‖ ≤ H
    rwa [F.apply_symm_apply,← dist_eq_norm,← Metric.mem_closedBall]
  have hh := h Q (hQ.trans hd) (rawTime e x) H B hH hB hb r hr (F t)
    (by rw [Metric.mem_closedBall,dist_eq_norm]; exact ht)
  rwa [he,F.symm_apply_apply] at hh

end SarnakK.PrimeTransfer.ArchPeriod
