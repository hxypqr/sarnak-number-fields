module

public import SarnakK.PlaneKCubicWave

/-!
# The change in a cubic chart observable under right-invariant displacement
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

variable {Q : Space r → ℝ} {χ : Space r → ℂ} {K : ℝ}

theorem displacement (a b : H r) : ‖a.x-b.x‖ ≤ ‖coord r (a*b⁻¹)‖ := by
  rw [← delta_x]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact read_bound _ (xx i)

theorem jet_bound (b : H r) {x : Space r} (hx : ‖x‖ ≤ 1) :
    |evalJet b x| ≤ (1+(r:ℝ)+(r:ℝ)^2)*‖coord r b‖ := by
  have ht (i) := (abs_coord x i).trans hx
  have hp : |pair b.y x| ≤ (r:ℝ)*‖coord r b‖ := by
    refine (abs_pair _ _ hx).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact read_bound b (yy i)
  have hh : |quad b.a x| ≤ (r:ℝ)^2*‖coord r b‖ := by
    rw [sq,mul_assoc]
    have hsum (f : Fin r → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) : |∑ i, f i| ≤ (r:ℝ)*B := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    refine hsum _ _ fun i => hsum _ _ fun j => ?_
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (ht j)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (ht i)).trans (read_bound b (aa i j)))
  rw [evalJet,add_mul,add_mul,one_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (read_bound b (zz r)) hp)) hh)

theorem angle_lip (hQ : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |Q u - Q v| ≤ 3*(r:ℝ)^3*‖u-v‖) (a b : H r) (k : Fin r → ℤ)
    (ha : ‖a.x+embed k‖ ≤ 1) (hb : ‖b.x+embed k‖ ≤ 1) :
    |angle Q a k - angle Q b k| ≤ (1+r+(r:ℝ)^2+3*(r:ℝ)^3)*‖coord r (a*b⁻¹)‖ := by
  rw [angle,angle,add_sub_add_comm,← eval_delta,add_mul]
  refine (abs_add_le ..).trans (add_le_add (jet_bound _ hb) ((hQ _ _ ha hb).trans ?_))
  rw [add_sub_add_right_eq_sub]
  exact mul_le_mul_of_nonneg_left (displacement a b) (by positivity)

theorem patch_lip (hQ : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |Q u - Q v| ≤ 3*(r:ℝ)^3*‖u-v‖) (hk : 0 ≤ K)
    (hχ : ∀ v, ‖χ v‖ ≤ 1) (hl : ∀ v w, ‖χ v-χ w‖ ≤ K*‖v-w‖)
    (a b : H r) (k : Fin r → ℤ) (ha : ‖a.x+embed k‖ ≤ 1) (hb : ‖b.x+embed k‖ ≤ 1) :
    ‖patch Q χ a k - patch Q χ b k‖ ≤
      (K+100*((r:ℝ)+1)^3)*‖coord r (a*b⁻¹)‖ := by
  let u := a.x+embed k
  let v := b.x+embed k
  have he : patch Q χ a k - patch Q χ b k =
      (χ u-χ v)*Torus.phase (angle Q a k) +
      χ v*(Torus.phase (angle Q a k)-Torus.phase (angle Q b k)) := by
    unfold patch u v; ring
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Torus.phase_norm,mul_one]
    refine (hl u v).trans (mul_le_mul_of_nonneg_left ?_ hk)
    rw [show u-v = a.x-b.x from add_sub_add_right_eq_sub ..]
    exact (displacement a b)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans
    ((Torus.phase_lip _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (angle_lip hQ a b k ha hb) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith [Nat.cast_nonneg (α:=ℝ) r,sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ)^3 by positivity]

end SarnakK.Hecke.CoordinateInverse.Cubic
