module

public import SarnakK.PlaneKHeisWave

/-!
# Lipschitz bounds in the right-invariant displacement coordinates
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

variable {Q : Fin r → Fin r → ℝ} {χ : Space r → ℂ} {K : ℝ}

theorem displacement (a b : H r) :
    ‖a.x-b.x‖ ≤ ‖coord r (a*b⁻¹)‖ ∧ ‖a.y-b.y‖ ≤ ‖coord r (a*b⁻¹)‖ ∧
    |a.z-b.z-pair (a.y-b.y) b.x| ≤ ‖coord r (a*b⁻¹)‖ := by
  rw [mul_inv]
  let c : H r := ⟨a.x-b.x,a.y-b.y,a.z-b.z-pair (a.y-b.y) b.x⟩
  have hx (i : Fin r) := norm_le_pi_norm (atIndex c) (left i)
  have hy (i : Fin r) := norm_le_pi_norm (atIndex c) (right i)
  have hz := abs_coord (atIndex c) (centre r)
  simp only [at_left,at_right,at_centre] at hx hy hz
  exact ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hx,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hy,hz⟩

theorem angle_lip (hQ : ∀ i j, |Q i j| ≤ 1) (a b : H r) (k : Fin r → ℤ)
    (ha : ‖a.x+embed k‖ ≤ 1) (hb : ‖b.x+embed k‖ ≤ 1) :
    |angle Q a k - angle Q b k| ≤ (1+r+2*(r:ℝ)^2)*‖coord r (a*b⁻¹)‖ := by
  obtain ⟨hx,hy,hz⟩ := displacement a b
  have he : angle Q a k - angle Q b k = a.z-b.z-pair (a.y-b.y) b.x +
      pair (a.y-b.y) (b.x+embed k) + (quad Q (a.x+embed k) - quad Q (b.x+embed k)) := by
    simp only [angle,pair_add_right,pair_sub_left]
    abel
  have hq := quad_lip Q hQ _ _ ha hb
  rw [add_sub_add_right_eq_sub] at hq
  rw [he,add_mul,add_mul,one_mul]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hz ?_)) ?_)
  · exact (abs_pair _ _ hb).trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
  exact hq.trans (mul_le_mul_of_nonneg_left hx (by positivity))

theorem patch_lip (hQ : ∀ i j, |Q i j| ≤ 1) (hk : 0 ≤ K)
    (hχ : ∀ v, ‖χ v‖ ≤ 1) (hl : ∀ v w, ‖χ v-χ w‖ ≤ K*‖v-w‖)
    (a b : H r) (k : Fin r → ℤ) (ha : ‖a.x+embed k‖ ≤ 1) (hb : ‖b.x+embed k‖ ≤ 1) :
    ‖patch Q χ a k - patch Q χ b k‖ ≤
      (K+100*((r:ℝ)+1)^2)*‖coord r (a*b⁻¹)‖ := by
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
    exact (displacement a b).1
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans
    ((Torus.phase_lip _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (angle_lip hQ a b k ha hb) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) r)]) (norm_nonneg _)

end SarnakK.Hecke.CoordinateInverse.Heisenberg
