module

public import SarnakK.RaisingBridgeLong

/-!
# The real pairing on a finite box

All pairings and energies are unnormalized. This convention also
works on empty residue slices. The quadratic identity below gives a
finite bound on the length of the separating mixture.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

def dot (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

def score (f g : V → ℂ) : ℝ := ∑ v, dot (f v) (g v)

def energy (f : V → ℂ) : ℝ := ∑ v, ‖f v‖^2

def unit (f : V → ℂ) : Prop := ∀ v, ‖f v‖ ≤ 1

theorem dot_self (x : ℂ) : dot x x = ‖x‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  rfl

theorem dot_le (x y : ℂ) : |dot x y| ≤ ‖x‖ * ‖y‖ := by
  have h : dot x y = (x * star y).re := by simp [dot]
  rw [h,← norm_star y,← norm_mul]
  exact Complex.abs_re_le_norm _

theorem score_zero (f : V → ℂ) : score 0 f = 0 := by simp [score,dot]

theorem score_self (f : V → ℂ) : score f f = energy f := by simp [score,dot_self,energy]

theorem score_comm (f g : V → ℂ) : score f g = score g f := by
  exact Finset.sum_congr rfl fun _ _ => by unfold dot; ring

theorem score_sub (f g w : V → ℂ) : score (f-g) w = score f w - score g w := by
  simp only [score,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [dot,sub_mul]; ring

theorem score_add (f g w : V → ℂ) : score (f+g) w = score f w + score g w := by
  simp only [score,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [dot,add_mul]; ring

theorem score_scale (r : ℝ) (f w : V → ℂ) : score (r • f) w = r * score f w := by
  simp only [score,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [dot]; ring

theorem score_weighted {D : Type} [Fintype D] (p : D → ℝ) (f : D → V → ℂ) (w : V → ℂ) :
    score (∑ i, p i • f i) w = ∑ i, p i * score (f i) w := by
  let T : (V → ℂ) →ₗ[ℝ] ℝ := {
    toFun := fun g => score g w
    map_add' := fun g h => score_add g h w
    map_smul' := fun c g => score_scale c g w }
  exact (map_sum T _ _).trans (Finset.sum_congr rfl fun i _ => score_scale _ _ _)

theorem energy_nonneg (f : V → ℂ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_le {f : V → ℂ} (hf : unit f) : energy f ≤ Fintype.card V := by
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (s := Finset.univ) ?_).trans_eq ?_
  · intro v _
    exact (pow_le_pow_left₀ (norm_nonneg _) (hf v) 2).trans_eq (one_pow _)
  · simp

theorem energy_mid (f g : V → ℂ) :
    energy f + energy g - 2 * energy ((1/2:ℝ) • (f+g)) = energy (f-g) / 2 := by
  simp only [energy,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem penalty {τ : ℝ} (ht : 0 < τ) (f w : V → ℂ) :
    -(τ / 4) * energy w ≤ 1 / τ * energy f + score f w := by
  simp only [score,energy,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [dot,Complex.sq_norm,Complex.normSq_apply]
  field_simp
  nlinarith only [sq_nonneg (2*(f v).re + τ*(w v).re),sq_nonneg (2*(f v).im + τ*(w v).im)]

end SarnakK.PrimeTransfer.MarkWave
