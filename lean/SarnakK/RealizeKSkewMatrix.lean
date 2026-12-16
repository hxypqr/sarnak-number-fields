module

public import SarnakK.RealizeKCrossAverage
public import SarnakK.RealizeKSkew

/-!
# Bounding a weighted skew form against two independent distributions

The common shift is the sum of two independent samples. Fixing the
crossed samples leaves one free sample from each of the prescribed
families. Cauchy–Schwarz then leaves an unweighted character mean.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {I J G : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [AddCommGroup G] [Fintype G] {φ : G → AddChar G ℂ} {U : Set G}

omit [Nonempty I] in
theorem matrix_bound (K : I → J → ℂ) {a : I → ℂ} {b : J → ℂ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖𝔼 i, 𝔼 j, a i * K i j * b j‖^2 ≤ 𝔼 i, 𝔼 k, ‖𝔼 j, K i j * conj (K k j)‖ := by
  rw [Finset.expect_comm]
  simp_rw [← Finset.expect_mul]
  refine (strip_factor hb (fun j i => a i * K i j)).trans ?_
  rw [Finset.expect_comm]
  conv_lhs =>
    arg 1; arg 2; ext i; rw [Finset.expect_comm]
  refine (double_norm _).trans (Finset.expect_le_expect fun i _ =>
    Finset.expect_le_expect fun k _ => ?_)
  have he (j : J) : a i * K i j * conj (a k * K k j) =
      a i * conj (a k) * (K i j * conj (K k j)) := by rw [map_mul]; ring
  simp only [he,← Finset.mul_expect]
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _)
    (ha _)).trans (ha _))

theorem skew_matrix (h : LocallyAdditive φ U) {u : I → G} {v : J → G}
    (hu : ∀ i, u i ∈ U) (hv : ∀ j, v j ∈ U)
    (hs : ∀ i j, u i + v j ∈ U) (hd : ∀ i k, u i - u k ∈ U)
    {a : I × J → ℂ} (ha : ∀ p, ‖a p‖ ≤ 1) :
    ‖𝔼 p : I × J, 𝔼 q : I × J, a p * conj (a q) *
      skew φ (u p.1 + v p.2) (u q.1 + v q.2)‖^2 ≤
      𝔼 i, 𝔼 k, ‖𝔼 j, skew φ (u i - u k) (v j)‖ := by
  let F (p : J × I) (i : I) (j : J) := a (i,p.1) * conj (a (p.2,j)) *
    skew φ (u i + v p.1) (u p.2 + v j)
  have he : (𝔼 p : I × J, 𝔼 q : I × J, a p * conj (a q) *
      skew φ (u p.1 + v p.2) (u q.1 + v q.2)) =
      𝔼 p : J × I, 𝔼 i, 𝔼 j, F p i j := by
    simp only [← Finset.univ_product_univ,Finset.expect_product,F]
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_average _) 2).trans
    ((square_average _).trans (Finset.expect_le Finset.univ_nonempty fun p _ => ?_))
  let b (i : I) := a (i,p.1) * skew φ (u i) (u p.2)
  let c (j : J) := conj (a (p.2,j)) * skew φ (v p.1) (u p.2 + v j)
  have hb (i : I) : ‖b i‖ ≤ 1 := by simp only [b,norm_mul,skew_norm,mul_one]; exact ha _
  have hc (j : J) : ‖c j‖ ≤ 1 := by
    simp only [c,norm_mul,skew_norm,mul_one,Complex.norm_conj]
    exact ha _
  have hf (i : I) (j : J) : F p i j = b i * skew φ (u i) (v j) * c j := by
    simp only [F,b,c,h.skew_add (hu i) (hv p.1) (hs _ _),
      h.skew_add_right (hu p.2) (hv j) (hs _ _) (u i)]
    ring
  simp only [hf,h.skew_sub (hu _) (hu _) (hd _ _)]
  exact matrix_bound (fun i j => skew φ (u i) (v j)) hb hc

end SarnakK.Hecke.CoordinateInverse.Derivative
