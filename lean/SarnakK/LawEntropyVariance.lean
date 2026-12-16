module

public import SarnakK.LawEntropyAtoms

/-!
# Lifting the finite entropy estimate without rounding the target

For a target that need not be determined by any of the messages, integrate
the squared loss separately on each joint cell. All tables incur the same
additional nonnegative term, the variance on the cells. Adding this term
to both squared losses preserves the additive error in the root losses.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integrable_sq_shift {Y : Ω → ℝ}
    (hy : Integrable Y μ) (h2 : Integrable (fun s => (Y s)^2) μ) (t : ℝ) :
    Integrable (fun s => (Y s - t)^2) μ := by
  have he : (fun s => (Y s - t)^2) = fun s => (Y s)^2 - 2*t*Y s + t^2 := by
    funext s
    ring
  rw [he]
  exact (h2.sub (hy.const_mul (2*t))).add (integrable_const _)

def atomMean (μ : Measure Ω) (S : Set Ω) (Y : Ω → ℝ) : ℝ :=
  (∫ s in S, Y s ∂μ) / μ.real S

theorem centered_atom_integral (S : Set Ω) {Y : Ω → ℝ} (hy : Integrable Y μ) :
    (∫ s in S, Y s - atomMean μ S Y ∂μ) = 0 := by
  by_cases hz : μ S = 0
  · exact setIntegral_measure_zero _ hz
  have hn : μ.real S ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ S)).mpr hz
  rw [integral_sub hy.restrict (integrable_const _),setIntegral_const,smul_eq_mul,
    atomMean,mul_div_cancel₀ _ hn,sub_self]

theorem atom_loss_identity (S : Set Ω) {Y : Ω → ℝ}
    (hy : Integrable Y μ) (h2 : Integrable (fun s => (Y s)^2) μ) (t : ℝ) :
    (∫ s in S, (Y s - t)^2 ∂μ) =
      μ.real S * (atomMean μ S Y - t)^2 +
        ∫ s in S, (Y s - atomMean μ S Y)^2 ∂μ := by
  let z := atomMean μ S Y
  have he : (fun s => (Y s - t)^2) =
      fun s => ((z-t)^2 + 2*(z-t)*(Y s-z)) + (Y s-z)^2 := by
    funext s
    ring
  have hi : Integrable (fun s => 2*(z-t)*(Y s-z)) μ :=
    (hy.sub (integrable_const z)).const_mul _
  have hj : Integrable (fun s => (z-t)^2 + 2*(z-t)*(Y s-z)) μ :=
    (integrable_const ((z-t)^2)).add hi
  rw [he,integral_add hj.restrict (integrable_sq_shift hy h2 z).restrict,
    integral_add (integrable_const ((z-t)^2)) hi.restrict,setIntegral_const,smul_eq_mul,
    integral_const_mul,centered_atom_integral S hy,mul_zero,add_zero]

theorem sqrt_add_variance {E F r t : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (h : Real.sqrt E ≤ Real.sqrt F + t) :
    Real.sqrt (E + r) ≤ Real.sqrt (F + r) + t := by
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hE,add_sq,Real.sq_sqrt hF] at h1
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) ht,?_⟩
  rw [add_sq,Real.sq_sqrt (add_nonneg hF hr)]
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_right hr :
    F ≤ F + r)) ht
  linarith only [h1,h2]

variable {B X V D : Type} [Fintype B] [Fintype X] [Fintype V] [Fintype D]

def meanTable (μ : Measure Ω) (u : Ω → B) (a : Ω → X)
    (Y : V → Ω → ℝ) (b : B) (v : V) (x : X) : ℝ :=
  atomMean μ (jointCell u a b x) (Y v)

def tableVariance (μ : Measure Ω) (u : Ω → B) (a : Ω → X)
    (π : B → V → D → ℝ) (Y : V → Ω → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ x, ∑ d, π b v d *
    ∫ s in jointCell u a b x, (Y v s - meanTable μ u a Y b v x)^2 ∂μ

def tableLoss (p : B → X → ℝ) (m : B → V → ℝ) (q : B → V → D → ℝ)
    (Z : B → V → X → ℝ) (A : B → V → X → D → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ x, m b v * p b x * ∑ d, q b v d * (Z b v x - A b v x d)^2

theorem tableVariance_nonneg (μ : Measure Ω) (u : Ω → B) (a : Ω → X)
    (π : B → V → D → ℝ) (hπ : ∀ b v d, 0 ≤ π b v d) (Y : V → Ω → ℝ) :
    0 ≤ tableVariance μ u a π Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun d _ => mul_nonneg (hπ _ _ d) (integral_nonneg fun _ => sq_nonneg _)

theorem tableLoss_nonneg {p : B → X → ℝ} {m : B → V → ℝ} {q : B → V → D → ℝ}
    {β : ℝ} (h : RowLaw m q β) (hp : ∀ b x, 0 ≤ p b x)
    (Z : B → V → X → ℝ) (A : B → V → X → D → ℝ) : 0 ≤ tableLoss p m q Z A :=
  Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (h.mass b v) (hp b x))
      (Finset.sum_nonneg fun d _ => mul_nonneg (h.nonneg b v d) (sq_nonneg _))

theorem constant_tableLoss {m : B → V → ℝ} {q : B → V → D → ℝ} {β : ℝ}
    (h : RowLaw m q β) (p : B → X → ℝ) (Z C : B → V → X → ℝ) :
    tableLoss p m q Z (fun b v x _ => C b v x) = mse p m Z C := by
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => ?_
  rcases h.normalized b v with he | he
  · simp [he]
  rw [← Finset.sum_mul,he,one_mul]

set_option maxHeartbeats 1000000 in
theorem integrated_tableLoss [Nonempty X] (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → B) (a : Ω → X) (hm : ∀ b x, MeasurableSet (jointCell u a b x))
    (π : B → V → D → ℝ) (hπ : ∀ b v d, 0 ≤ π b v d)
    (Y : V → Ω → ℝ) (hy : ∀ v, Integrable (Y v) μ)
    (h2 : ∀ v, Integrable (fun s => (Y v s)^2) μ)
    (A : B → V → X → D → ℝ) :
    (∫ s, ∑ v, ∑ d, π (u s) v d * (Y v s - A (u s) v (a s) d)^2 ∂μ) =
      tableLoss (atomLaw μ u a) (jointMass (publicMass μ u a) π) (rowFraction π)
        (meanTable μ u a Y) A + tableVariance μ u a π Y := by
  let F (b : B) (x : X) (v : V) (d : D) (s : Ω) := π b v d * (Y v s - A b v x d)^2
  have hi (b : B) (x : X) (v : V) (d : D) : Integrable (F b x v d) μ :=
    (integrable_sq_shift (hy v) (h2 v) _).const_mul _
  rw [integral_jointCells μ u a hm (fun b x s => ∑ v, ∑ d, F b x v d s)
    (fun b x => integrable_finsetSum _ fun v _ =>
      integrable_finsetSum _ fun d _ => hi b x v d)]
  unfold tableLoss tableVariance
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (f := fun v x =>
    jointMass (publicMass μ u a) π b v * atomLaw μ u a b x *
      (∑ d, rowFraction π b v d * (meanTable μ u a Y b v x - A b v x d)^2) +
      ∑ d, π b v d * ∫ s in jointCell u a b x, (Y v s - meanTable μ u a Y b v x)^2 ∂μ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ fun d _ => (hi b x v d).restrict)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ (fun d _ => (hi b x v d).restrict),Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold F
  rw [integral_const_mul,atom_loss_identity _ (hy v) (h2 v)]
  have he : jointMass (publicMass μ u a) π b v * atomLaw μ u a b x * rowFraction π b v d =
      π b v d * μ.real (jointCell u a b x) := by
    rw [jointMass,← publicMass_mul_atomLaw μ u a b x,
      ← siteMass_mul_rowFraction π hπ b v d]
    ring
  rw [← mul_assoc _ (rowFraction π b v d),he]
  unfold meanTable
  ring

end SarnakK.Information
