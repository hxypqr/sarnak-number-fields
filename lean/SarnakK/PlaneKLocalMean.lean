module

public import SarnakK.RealizeKSkewBound
public import SarnakK.PlaneKConvolution

/-!
# Localizing a bilinear mean to two translates of any given set
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)} {r : ℕ}
  {B : Finset G} {f g α : G → ℂ} {φ ψ : G → AddChar G ℂ} {δ η τ σ : ℝ}

def gate (A : Set G) (x : G) : ℝ := if x ∈ A then 1 else 0

omit [AddCommGroup G] in
theorem gate_mean (A : Set G) : (𝔼 u, (gate A u:ℂ)) = (density A:ℂ) := by
  change (𝔼 u, (gate A u:ℂ)) = ((𝔼 u, gate A u:ℝ):ℂ)
  simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem localized_mean (A : Set G) {F : G → G → ℂ} (hm : δ ≤ ‖𝔼 a, 𝔼 x, F a x‖) :
    ∃ a x, (density A)^2 * δ ≤
      ‖𝔼 u, 𝔼 v, (gate A u:ℂ)*gate A v*F (a+u) (x+v)‖ := by
  let W (a x u v : G) := (gate A u:ℂ)*gate A v*F (a+u) (x+v)
  have hw (u v : G) : (𝔼 a, 𝔼 x, W a x u v) =
      (gate A u:ℂ)*gate A v*(𝔼 a, 𝔼 x, F a x) := by
    simp only [W,← Finset.mul_expect]
    congr 1
    refine Fintype.expect_equiv (Equiv.addRight u) _ _ fun a => ?_
    exact Fintype.expect_equiv (Equiv.addRight v) _ _ fun x => rfl
  have he : (𝔼 a, 𝔼 x, 𝔼 u, 𝔼 v, W a x u v) =
      (density A:ℂ)^2 * (𝔼 a, 𝔼 x, F a x) := by
    have hx (a : G) : (𝔼 x, 𝔼 u, 𝔼 v, W a x u v) =
        𝔼 u, 𝔼 v, 𝔼 x, W a x u v := by
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun _ _ => Finset.expect_comm ..
    simp only [hx]
    rw [Finset.expect_comm]
    have hy (u : G) : (𝔼 a, 𝔼 v, 𝔼 x, W a x u v) =
        𝔼 v, 𝔼 a, 𝔼 x, W a x u v := Finset.expect_comm ..
    simp only [hy,hw,← Finset.expect_mul,← Finset.mul_expect,gate_mean,sq]
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : G × G => ‖𝔼 u, 𝔼 v, W p.1 p.2 u v‖) Finset.univ_nonempty
  refine ⟨p.1,p.2,?_⟩
  have hi := double_norm (fun a x => 𝔼 u, 𝔼 v, W a x u v)
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hi
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans (hi.trans
    (Finset.expect_le Finset.univ_nonempty fun a _ =>
      Finset.expect_le Finset.univ_nonempty fun x _ => hp (a,x) (Finset.mem_univ _)))

omit [AddCommGroup G] in
theorem localized_error (A : Set G) {F H : G → G → ℂ}
    (he : ∀ u ∈ A, ∀ v ∈ A, ‖F u v - H u v‖ ≤ δ/2)
    (hm : density A ^ 2 * δ ≤ ‖𝔼 u, 𝔼 v, (gate A u:ℂ)*gate A v*F u v‖) :
    density A ^ 2 * (δ/2) ≤ ‖𝔼 u, 𝔼 v, (gate A u:ℂ)*gate A v*H u v‖ := by
  let P (K : G → G → ℂ) (u v : G) := (gate A u:ℂ)*gate A v*K u v
  have hh (u v) : ‖P F u v - P H u v‖ ≤ gate A u * gate A v * (δ/2) := by
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · simpa [P,gate,hu,hv] using he u hu v hv
      simp [P,gate,hv]
    simp [P,gate,hu]
  have hr : (𝔼 u, 𝔼 v, gate A u * gate A v * (δ/2)) = density A ^ 2 * (δ/2) := by
    simp only [← Finset.expect_mul,← Finset.mul_expect,sq]
    rfl
  have hi : ‖(𝔼 u, 𝔼 v, P F u v)-(𝔼 u, 𝔼 v, P H u v)‖ ≤ density A ^ 2 * (δ/2) := by
    simp only [← Finset.expect_sub_distrib]
    refine (double_norm _).trans ?_
    rw [← hr]
    exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => hh u v
  change density A ^ 2 * δ ≤ ‖𝔼 u, 𝔼 v, P F u v‖ at hm
  change density A ^ 2 * (δ/2) ≤ ‖𝔼 u, 𝔼 v, P H u v‖
  linarith [(le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans hi)]

end SarnakK.Hecke.CoordinateInverse.Derivative
