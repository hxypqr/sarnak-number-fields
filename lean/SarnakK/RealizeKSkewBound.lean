module

public import SarnakK.RealizeKSkewMatrix
public import SarnakK.RealizeKSkewFactor

/-!
# A local symmetry inequality with arbitrary samples

A large derivative correlation controls the noncommutativity detected
by any two finite sample distributions inside the local domain. The
right hand side has no weights and the two samples need not have
comparable cardinalities.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
  {φ ψ : G → AddChar G ℂ} {U : Set G} {α g f : G → ℂ} {δ : ℝ}

def SkewBound (φ : G → AddChar G ℂ) (U : Set G) (η : ℝ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (u : I → G) (v : J → G), (∀ i, u i ∈ U) → (∀ j, v j ∈ U) →
    (∀ i j, u i + v j ∈ U) → (∀ i k, u i - u k ∈ U) →
    (∀ i j k l, (u i + v j) - (u k + v l) ∈ U) →
      η ≤ 𝔼 i, 𝔼 k, ‖𝔼 j, skew φ (u i - u k) (v j)‖

theorem skew_bound (h : LocallyAdditive φ U)
    (he : ∀ x, α x ≠ 0 → ∀ y, α y ≠ 0 → φ (x-y) = ψ x - ψ y)
    (ha : ∀ x, ‖α x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : 0 ≤ δ) (hm : δ ≤ ‖𝔼 a, 𝔼 x, weighted α ψ g a x * f (x+a)‖) :
    SkewBound φ U (δ^4) := by
  intro I J _ _ _ _ u v hu hv hs hd' hdiff
  let s (p : I × J) := u p.1 + v p.2
  have hmem (p) : s p ∈ U := hs _ _
  have hsub (p q) : s p - s q ∈ U := hdiff _ _ _ _
  have hcs := (pow_le_pow_left₀ hd hm 2).trans (cross_average s hf _)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hcs 2).trans ((square_average _).trans ?_)
  refine Finset.expect_le Finset.univ_nonempty fun a _ => (square_average _).trans
    (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
  obtain ⟨b,hb,hb'⟩ := factor_cross h he hmem hsub ha hg a x
  simp only [hb']
  exact skew_matrix h hu hv hs hd' hb

theorem skew_of_spectrum {B : Finset G} {η : ℝ} (h : LocallyAdditive φ U)
    (he : ∀ x ∈ B, ∀ y ∈ B, φ (x-y) = ψ x - ψ y)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 ≤ δ) (hη : 0 ≤ η)
    (hb : η * Fintype.card G ≤ (B.card:ℝ))
    (hc : ∀ t ∈ B, δ ≤ ‖coefficient (multiplicativeDiff f t) (ψ t)‖^2) :
    SkewBound φ U ((η*δ)^4) := by
  let c (t : G) := coefficient (multiplicativeDiff f t) (ψ t)
  let α (t : G) := if t ∈ B then conj (c t) else 0
  let g (x : G) := conj (f x)
  let w (t : G) := if t ∈ B then ‖c t‖^2 else (0:ℝ)
  have ha (t : G) : ‖α t‖ ≤ 1 := by
    by_cases ht : t ∈ B
    · rw [show α t = _ from ite_eq_left ht,Complex.norm_conj]
      exact coefficient_bound (diff_bound hf _) _
    simp [α,ht]
  have hs (t : G) (ht : α t ≠ 0) : t ∈ B := of_not_not fun hn => ht (ite_eq_right hn)
  refine skew_bound h (fun x hx y hy => he x (hs x hx) y (hs y hy)) ha
    (g := g) (fun x => by rw [show g x = conj _ from rfl,Complex.norm_conj]; exact hf _)
    hf (mul_nonneg hη hd) ?_
  have hc' (t : G) : (𝔼 x, weighted α ψ g t x * f (x+t)) = (w t:ℂ) := by
    have hr (x : G) : weighted α ψ g t x * f (x+t) =
        (multiplicativeDiff f t x * ψ t x) * α t := by
      unfold weighted multiplicativeDiff g
      ring
    simp only [hr,← Finset.expect_mul]
    change c t * α t = _
    by_cases ht : t ∈ B
    · simp only [α,w,ite_eq_left ht,Complex.mul_conj',Complex.ofReal_pow]
    simp [α,w,ht]
  have hw : η * δ ≤ 𝔼 t, w t := by
    rw [Fintype.expect_eq_sum_div_card,le_div_iff₀ (by positivity),mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hb hd).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    simp only [w,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_le_sum hc
  simp only [hc']
  have hw' : (𝔼 t, (w t:ℂ)) = ((𝔼 t, w t:ℝ):ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  rw [hw',Complex.norm_real,Real.norm_eq_abs]
  exact hw.trans (le_abs_self _)

end SarnakK.Hecke.CoordinateInverse.Derivative
