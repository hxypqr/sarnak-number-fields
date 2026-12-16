module

public import SarnakK.PlaneKHeisGroup

/-!
# Real quadratic forms on the horizontal block
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Heisenberg
open Malcev PrimeTransfer MvPolynomial
open scoped Classical BigOperators

variable {r D : ℕ}

def bil (Q : Fin r → Fin r → ℝ) (v w : Space r) := ∑ i, ∑ j, Q i j * v i * w j
def quad (Q : Fin r → Fin r → ℝ) (v : Space r) := bil Q v v
def grad (Q : Fin r → Fin r → ℝ) (v : Space r) (i : Fin r) :=
  (∑ j, Q i j * v j) + ∑ j, Q j i * v j

variable (Q : Fin r → Fin r → ℝ)

theorem bil_add_left (u v w : Space r) : bil Q (u+v) w = bil Q u w + bil Q v w := by
  simp only [bil,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem bil_add_right (u v w : Space r) : bil Q u (v+w) = bil Q u v + bil Q u w := by
  simp only [bil,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem grad_add (u v : Space r) : grad Q (u+v) = grad Q u + grad Q v := by
  funext i
  simp only [grad,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  abel

theorem grad_sub (u v : Space r) : grad Q (u-v) = grad Q u - grad Q v := by
  rw [eq_sub_iff_add_eq,← grad_add,sub_add_cancel]

theorem grad_pair (u v : Space r) : pair (grad Q u) v = bil Q v u + bil Q u v := by
  simp only [pair,grad,add_mul,Finset.sum_add_distrib,Finset.sum_mul,bil]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_comm]

theorem quad_add (u v : Space r) :
    quad Q (u+v) = quad Q u + pair (grad Q u) v + quad Q v := by
  rw [grad_pair,quad,quad,quad,bil_add_left,bil_add_right,bil_add_right]
  abel

theorem abs_coord (u : Space r) (i : Fin r) : |u i| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm u i

theorem abs_pair (u v : Space r) (hv : ‖v‖ ≤ 1) : |pair u v| ≤ r*‖u‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖u‖ ?_).trans_eq ?_
  · intro i _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((abs_coord v i).trans hv)).trans (abs_coord u i)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem abs_bil (hQ : ∀ i j, |Q i j| ≤ 1) (u v : Space r) :
    |bil Q u v| ≤ (r:ℝ)^2 * (‖u‖*‖v‖) := by
  unfold bil
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (r*(‖u‖*‖v‖)) ?_).trans_eq ?_
  · intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (‖u‖*‖v‖) ?_).trans_eq ?_
    · intro j _
      rw [abs_mul,abs_mul]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (hQ i j)).trans
        (abs_coord u i)) (abs_coord v j) (abs_nonneg _) (norm_nonneg _)
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc]

theorem quad_lip (hQ : ∀ i j, |Q i j| ≤ 1) (u v : Space r)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |quad Q u - quad Q v| ≤ 2*(r:ℝ)^2*‖u-v‖ := by
  have he : quad Q u - quad Q v = bil Q (u-v) u + bil Q v (u-v) := by
    have h₀ := bil_add_left Q (u-v) v u
    have h₁ := bil_add_right Q v (u-v) v
    rw [sub_add_cancel] at h₀ h₁
    rw [quad,quad,h₀,h₁]
    abel
  rw [he,two_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_bil Q hQ _ _).trans ?_)
    ((abs_bil Q hQ _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hu) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hv) (sq_nonneg _)

end SarnakK.Hecke.CoordinateInverse.Heisenberg
