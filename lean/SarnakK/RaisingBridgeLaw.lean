module

public import SarnakK.RaisingBridgeModel

/-!
# Joint probabilities of the sampled pair experiment

The product comparison has the same mass as the original joint law.
The common state and prime weights cancel inside the likelihood ratio.
Thus the entropy bound is the original weighted conditional information.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X Y Z O : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem posterior_pair_ac (p : X → ℝ) (a : X → Y) (b : X → Z)
    (o : X → O) (hp : ∀ t, 0 < p t) (x : X) (y : Y) (z : Z)
    (h : 0 < posterior p (fun t => (a t,b t)) o x (y,z)) :
    0 < posterior p a o x y * posterior p b o x z := by
  have hn := (posterior_law p (fun t => (a t,b t)) o (fun t => (hp t).le) (hp x)).1
  apply mul_pos
  · rw [← posterior_fst p a b o x y]
    exact h.trans_le (Finset.single_le_sum (f := fun v =>
      posterior p (fun t => (a t,b t)) o x (y,v)) (fun v _ => hn _) (Finset.mem_univ z))
  · rw [← posterior_snd p a b o x z]
    exact h.trans_le (Finset.single_le_sum (f := fun v =>
      posterior p (fun t => (a t,b t)) o x (v,z)) (fun v _ => hn _) (Finset.mem_univ y))

theorem posterior_pair_mass (p : X → ℝ) (a : X → Y) (b : X → Z)
    (o : X → O) (hp : ∀ t, 0 < p t) (x : X) :
    ∑ v : Y × Z, posterior p (fun t => (a t,b t)) o x v =
      ∑ v : Y × Z, posterior p a o x v.1 * posterior p b o x v.2 := by
  have h (t : X) := (hp t).le
  rw [(posterior_law p _ o h (hp x)).2, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, (posterior_law p b o h (hp x)).2, mul_one,
    (posterior_law p a o h (hp x)).2]

variable {D : Type} [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) (o : X → O)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

theorem sampled_ac (i : PairIndex X R L)
    (h : 0 < F.joint o i) : 0 < (sampledExperiment F o T I J hJ).independent i := by
  rw [sampled_independent]
  have hw : 0 ≤ F.pairWeight i :=
    mul_nonneg (F.hp i.1).le (mul_nonneg (F.hw _) (F.hw _))
  unfold LabelData.joint at h
  rcases hw.eq_or_lt with hz|hz
  · simp [← hz] at h
  exact mul_pos hz (posterior_pair_ac F.p (F.label i.2.2.1) (F.label i.2.1) o
    F.hp i.1 i.2.2.2.1 i.2.2.2.2 (pos_of_mul_pos_right h hw))

theorem sampled_mass :
    ∑ i, F.joint o i = ∑ i, (sampledExperiment F o T I J hJ).independent i := by
  simp only [sampled_independent, LabelData.joint]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [LabelData.pairWeight, ← Finset.mul_sum]
  exact congrArg (_ * ·) (posterior_pair_mass F.p (F.label d) (F.label j) o F.hp x)

private theorem weighted_log_ratio (w p q : ℝ) :
    w * p * log (w * p / (w * q)) = w * (p * log (p / q)) := by
  by_cases h : w = 0
  · simp [h]
  rw [mul_div_mul_left _ _ h, mul_assoc]

set_option maxHeartbeats 950000 in
theorem sampled_information :
    (∑ i, F.joint o i * log (F.joint o i / (sampledExperiment F o T I J hJ).independent i)) =
    ∑ j, F.w j * ∑ d, F.w d * pairKL F.p (F.label d) (F.label j) o := by
  simp only [sampled_independent, LabelData.joint, weighted_log_ratio]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma, LabelData.pairWeight, pairKL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun v _ => ?_
  ring

end SarnakK.PrimeTransfer
