module

public import SarnakK.PlaneKLocalMean

/-!
# A Fourier coefficient from a product model on a small rectangle
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {S : Finset (AddChar G ℂ)} {r : ℕ}
  {B : Finset G} {f g α : G → ℂ} {φ ψ : G → AddChar G ℂ} {δ η τ σ : ℝ}

omit [AddCommGroup G] in
theorem gate_square {a : G → ℂ} (ha : ∀ u, ‖a u‖ ≤ 1) (A : Set G) :
    (𝔼 u, ‖(gate A u:ℂ)*a u‖^2) ≤ density A := by
  refine Finset.expect_le_expect fun u _ => ?_
  by_cases hu : u ∈ A
  · simpa [gate,hu] using pow_le_one₀ (norm_nonneg _) (ha u) (n := 2)
  simp [gate,hu]

theorem localized_product {A : Set G} {F : G → G → ℂ} {a b c : G → ℂ}
    (ha : ∀ u, ‖a u‖ ≤ 1) (hb : ∀ v, ‖b v‖ ≤ 1) (hA : 0 < density A) (hd : 0 < δ)
    (he : ∀ u ∈ A, ∀ v ∈ A, ‖F u v - a u * b v * c (u+v)‖ ≤ δ/2)
    (hm : density A ^ 2 * δ ≤ ‖𝔼 u, 𝔼 v, (gate A u:ℂ)*gate A v*F u v‖) :
    ∃ χ : AddChar G ℂ, density A * (δ/2) ≤ ‖coefficient c χ‖ := by
  have h := localized_error (H := fun u v => a u*b v*c (u+v)) A he hm
  have hw (u v : G) : (gate A u:ℂ)*gate A v*(a u*b v*c (u+v)) =
      ((gate A u:ℂ)*a u)*((gate A v:ℂ)*b v)*c (u+v) := by ring
  simp only [hw] at h
  rw [show density A * (δ/2) = density A ^ 2 * (δ/2) / density A by field_simp]
  exact convolution_frequency (gate_square ha A) (gate_square hb A) (by positivity) h

theorem spectrum_weight
    (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ)
    (hb : η * Fintype.card G ≤ (B.card:ℝ))
    (hc : ∀ t ∈ B, δ ≤ ‖coefficient (multiplicativeDiff f t) (ψ t)‖^2) :
    ∃ α : G → ℂ, (∀ t, ‖α t‖ ≤ 1) ∧ (∀ t, α t ≠ 0 → t ∈ B) ∧
      η*δ ≤ ‖𝔼 t, 𝔼 x, weighted α ψ (fun x => conj (f x)) t x * f (x+t)‖ := by
  let c (t : G) := coefficient (multiplicativeDiff f t) (ψ t)
  let α (t : G) := if t ∈ B then conj (c t) else 0
  let w (t : G) := if t ∈ B then ‖c t‖^2 else (0:ℝ)
  refine ⟨α,fun t => ?_,fun t ht => of_not_not fun hn => ht (ite_eq_right hn),?_⟩
  · by_cases ht : t ∈ B
    · rw [show α t = _ from ite_eq_left ht,Complex.norm_conj]
      exact coefficient_bound (diff_bound hf _) _
    simp [α,ht]
  have hc' (t : G) :
      (𝔼 x, weighted α ψ (fun x => conj (f x)) t x * f (x+t)) = (w t:ℂ) := by
    have hr (x : G) : weighted α ψ (fun x => conj (f x)) t x * f (x+t) =
        (multiplicativeDiff f t x * ψ t x) * α t := by
      unfold weighted multiplicativeDiff
      ring
    simp only [hr,← Finset.expect_mul]
    change c t * α t = _
    by_cases ht : t ∈ B
    · simp only [α,w,ite_eq_left ht,Complex.mul_conj',Complex.ofReal_pow]
    simp [α,w,ht]
  have hw : η * δ ≤ 𝔼 t, w t := by
    rw [Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity),mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hb hd.le).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    simp only [w,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_le_sum hc
  have hw' : (𝔼 t, (w t:ℂ)) = ((𝔼 t, w t:ℝ):ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  simp only [hc',hw',Complex.norm_real,Real.norm_eq_abs]
  exact hw.trans (le_abs_self _)

end SarnakK.Hecke.CoordinateInverse.Derivative
