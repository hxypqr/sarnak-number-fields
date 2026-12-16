module

public import SarnakK.RealizeKSkewBound
public import SarnakK.RealizeKSkewProduct

/-!
# Cancellation along one separated coordinate

Geometric series give a small product average whenever one factor
is separated from the trivial character. Only the chosen coordinate
has to exhibit cancellation.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]
  {S : Finset (AddChar G ℂ)} {ρ σ ε η : ℝ} {φ : G → AddChar G ℂ}
  {M : ℕ}

theorem geometric_average {z : ℂ} (hz : ‖z‖ = 1) (hm : 0 < M) :
    ‖𝔼 n : Fin M, z^n.val‖ * (M * ‖z-1‖) ≤ 2 := by
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,Fintype.card_fin,
    ← Finset.sum_range (fun n => z^n)]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,hz,one_pow,norm_one]
  norm_num

theorem small_factor {z : ℂ} (hz : ‖z‖ = 1) (hε : 0 < ε) (hη : 0 < η)
    (hm : 0 < M) (hm' : 8 ≤ η * (M * ε)) (hs : ε/2 ≤ ‖z-1‖) :
    ‖𝔼 n : Fin M, z^n.val‖ ≤ η/2 := by
  apply le_of_mul_le_mul_right _ (show 0 < (M:ℝ)*‖z-1‖ by
    have := (half_pos hε).trans_le hs
    positivity)
  refine (geometric_average hz hm).trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (Nat.cast_nonneg M)) (half_pos hη).le
  exact le_trans (by linarith) h

theorem separated_product {z : I → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (hε : 0 < ε) (hη : 0 < η) (hm : 0 < M) (hm' : 8 ≤ η * (M * ε))
    {i : I} (hs : ε/2 ≤ ‖z i-1‖) :
    ‖∏ k, 𝔼 n : Fin M, z k^n.val‖ ≤ η/2 := by
  let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
  have hb (k : I) : ‖𝔼 n : Fin M, z k^n.val‖ ≤ 1 := by
    refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun n _ => ?_)
    rw [norm_pow,hz,one_pow]
  rw [norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hb _))).trans
      (small_factor (hz _) hε hη hm hm' hs)

theorem average_off_diagonal [Nonempty I] {a : I → I → ℝ}
    (h : ∀ i k, a i k ≤ 1) (hs : ∀ i k, i ≠ k → a i k ≤ η)
    (hη : 0 ≤ η) :
    (𝔼 i, 𝔼 k, a i k) ≤ (Fintype.card I:ℝ)⁻¹ + η := by
  refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
  have he : (𝔼 k : I, ((if k = i then (1:ℝ) else 0) + η)) =
      (Fintype.card I:ℝ)⁻¹ + η := by
    rw [Finset.expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
    simp
  rw [← he]
  refine Finset.expect_le_expect fun k _ => ?_
  split
  · exact (h _ _).trans (le_add_of_nonneg_right hη)
  next hn => simpa using hs i k (Ne.symm hn)

end SarnakK.Hecke.CoordinateInverse.Derivative
