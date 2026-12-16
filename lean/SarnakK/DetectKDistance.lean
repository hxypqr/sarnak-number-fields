module

public import SarnakK.DetectKOrdered

/-!
# The chain distance induces the global chart topology
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke Lifting Topology
open scoped Classical BigOperators Manifold ContDiff

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}


variable {X : PolynomialSpace e} {s M : ℕ} (A : X.CentralData s M) (hg : X.ExactGrid)

namespace CentralData

local notation "r" => Fintype.card X.I

def larger : X.CentralData s (M+2) := by
  refine ⟨A.positive,A.bound,A.law.mono le_rfl (by omega),?_,A.Z,A.j,A.axis⟩
  obtain ⟨m,hm,hm',hl⟩ := A.lattice
  exact ⟨m,by omega,hm',hl⟩

theorem larger_chart : A.larger.chart hg = A.chart hg := by
  apply Equiv.ext
  intro v
  have he (n : ℕ) (hn : n ≤ r) : A.larger.partialProduct v n = A.partialProduct v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [A.larger.product_step v hn,A.product_step v hn,ih (by omega)]
      rfl
  exact he _ le_rfl

theorem larger_gauge : A.larger.secondGauge hg = A.secondGauge hg := by
  simp only [secondGauge,A.larger_chart hg]

def chartConstant (X : PolynomialSpace e) (s M : ℕ) :=
  conjugateCost (Fintype.card X.I) s (M+2) * (M+2)^chartPrice s (Fintype.card X.I)

theorem coord_lower (x y : X.G) :
    min 1 ‖X.coord (x*y⁻¹)‖ ≤ (chartConstant X s M:ℝ) * (A.secondGauge hg).δ x y := by
  have h := coord_le_length A.larger le_rfl x y
  refine h.trans ((mul_le_mul_of_nonneg_left (A.larger.compare hg le_rfl (by omega) x y)
    (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc,chartConstant,Nat.cast_mul,Nat.cast_pow]
  rw [A.larger_gauge hg]

theorem dist_open (U : Set X.G) : letI := X.euclidean
    IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, (A.secondGauge hg).δ x y < ε → y ∈ U := by
  let _ := X.euclidean
  let _ := A.group_topology
  constructor
  · intro ho x hx
    have hc : Continuous (fun v => X.coord.symm v * x) :=
      X.coordHomeo.symm.continuous.mul continuous_const
    have h0 : X.coord.symm 0 = 1 := by rw [← A.law.zero,Equiv.symm_apply_apply]
    obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0
      (by simpa [h0] using hx)
    have hp : 0 < (chartConstant X s M:ℝ) := by
      have := conjugateCost_pos r s (M+2)
      unfold chartConstant
      positivity
    refine ⟨min 1 a / chartConstant X s M,by positivity,?_⟩
    intro y hy
    rw [(A.secondGauge hg).delta_comm,lt_div_iff₀' hp] at hy
    have hv := (A.coord_lower hg y x).trans_lt hy
    have ht : ‖X.coord (y*x⁻¹)‖ < a := by
      rcases lt_min_iff.mp hv with ⟨h₁,h₂⟩
      cases le_total 1 ‖X.coord (y*x⁻¹)‖ with
      | inl h => rw [min_eq_left h] at h₁; exact (lt_irrefl _ h₁).elim
      | inr h => rwa [min_eq_right h] at h₂
    have hmem : X.coord (y*x⁻¹) ∈ Metric.ball (0 : X.I → ℝ) a := by
      rwa [Metric.mem_ball,dist_zero_right]
    simpa only [Set.mem_preimage,Equiv.symm_apply_apply,inv_mul_cancel_right] using ha' hmem
  intro h
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨a,ha,hh⟩ := h x hx
  have hc : Continuous (fun y => ‖(A.chart hg).symm (x*y⁻¹)‖) := by
    simp only [← A.second_homeo_inv hg]
    exact ((A.secondHomeo hg).symm.continuous.comp (continuous_const.mul continuous_inv)).norm
  refine ⟨_,?_,isOpen_lt hc (continuous_const (y := a)),?_⟩
  · exact fun y hy => hh y (((A.secondGauge hg).delta_le _ _).trans_lt hy)
  change ‖(A.chart hg).symm (x*x⁻¹)‖ < a
  rw [mul_inv_cancel,← A.chart_zero hg,Equiv.symm_apply_apply,norm_zero]
  exact ha

theorem second_eq (x y : X.G) (h : (A.secondGauge hg).δ x y = 0) : x = y := by
  have ht := A.coord_lower hg x y
  rw [h,mul_zero,min_le_iff] at ht
  have hz := norm_eq_zero.mp (le_antisymm (ht.resolve_left (by norm_num)) (norm_nonneg _))
  exact mul_inv_eq_one.mp (X.coord.injective (hz.trans A.law.zero.symm))

@[instance_reducible] def groupMetric : letI := X.euclidean; MetricSpace X.G :=
  letI := X.euclidean
  MetricSpace.ofDistTopology _ (A.secondGauge hg).delta_self (A.secondGauge hg).delta_comm
    (A.secondGauge hg).delta_triangle (A.dist_open hg) (A.second_eq hg)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
