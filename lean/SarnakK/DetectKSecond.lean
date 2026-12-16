module

public import SarnakK.DetectKSpeed

/-!
# Comparison with the distance in ordered generator coordinates

Only one direction is needed. A short path for the new chart is
short in the old metric. This also transfers the Lipschitz estimate
and the intrinsic character height to the new quotient.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r n : ℕ}
    (A : X.CentralData s M) (hg : X.ExactGrid)

def secondGauge : Gauge X.G where
  size x := ‖(A.chart hg).symm x‖
  nonneg _ := norm_nonneg _

def secondQuotient (u v : X.G ⧸ X.lattice) :=
  sInf {c | ∃ x y : X.G, (x : X.G ⧸ X.lattice) = u ∧
    (y : X.G ⧸ X.lattice) = v ∧ (A.secondGauge hg).δ x y = c}

theorem product_metric (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (v : X.I → ℝ) (hn : n ≤ Fintype.card X.I) :
    X.coordGauge.δ (A.partialProduct v n) 1 ≤ n * ((M:ℝ)^rayPrice s r * ‖v‖) := by
  induction n with
  | zero => rw [partialProduct,X.coordGauge.delta_self,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [A.product_step v hn,Nat.cast_succ n,add_mul,one_mul]
    refine (X.gauge_product _ _).trans (add_le_add (ih (by omega)) ?_)
    refine (A.ray_metric hr hm _ _).trans ?_
    rw [← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by positivity)

theorem chart_metric (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (x : X.G) :
    X.coordGauge.δ x 1 ≤ (M:ℝ)^chartPrice s r * (A.secondGauge hg).size x := by
  let v := (A.chart hg).symm x
  have hx : A.partialProduct v (Fintype.card X.I) = x := (A.chart hg).apply_symm_apply _
  have h := A.product_metric hr hm v le_rfl
  rw [hx] at h
  refine h.trans ?_
  rw [chartPrice,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.trans (exp_dom hm r)) (by positivity)

theorem compare (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M) (x y : X.G) :
    X.length x y ≤ (M:ℝ)^chartPrice s r * (A.secondGauge hg).δ x y := by
  let _ := X.coordGauge.metric
  have hM : 0 < M := by omega
  rw [X.length_eq_gauge A]
  refine (A.secondGauge hg).maximal (f := id) (by positivity) ?_ x y
  intro a b
  change X.coordGauge.δ a b ≤ _
  rw [← X.coordGauge.right a b b⁻¹,mul_inv_cancel]
  exact A.chart_metric hg hr hm _

theorem quotient_compare (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    (u v : X.G ⧸ X.lattice) :
    X.cosetLength u v ≤ (M:ℝ)^chartPrice s r * A.secondQuotient hg u v := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
  have hM : 0 < M := by omega
  have hp : 0 < (M:ℝ)^chartPrice s r := by positivity
  rw [mul_comm,← div_le_iff₀ hp]
  refine le_csInf ⟨_,x,y,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨a,b,ha,hb,rfl⟩
  rw [div_le_iff₀ hp,mul_comm]
  refine le_trans ?_ (A.compare hg hr hm a b)
  refine csInf_le ⟨0,?_⟩ ⟨a,b,ha,hb,rfl⟩
  rintro _ ⟨u,v,_,_,rfl⟩
  exact X.length_nonneg u v

theorem second_nonneg (u v : X.G ⧸ X.lattice) :
    0 ≤ A.secondQuotient hg u v := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective v
  refine le_csInf ⟨_,x,y,rfl,rfl,rfl⟩ ?_
  rintro _ ⟨a,b,_,_,rfl⟩
  let _ := (A.secondGauge hg).metric
  exact dist_nonneg (x := a) (y := b)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
