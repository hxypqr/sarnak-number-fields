module

public import SarnakK.PhaseKRows

/-!
# The central integral relation contradicts horizontal screening
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev MvPolynomial MixedCentral
open scoped Classical BigOperators

namespace HorizontalRows

variable {ι : Type} {r t d U N : ℕ}
    {p : Presentation} {M : Realization p}


variable {κ : Type} [Fintype κ] {K : ℝ}

theorem pair_bound {u v : κ → ℝ} {B : ℝ} (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ B) :
    |pair u v| ≤ Fintype.card κ*K*B := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (b := ∑ _i : κ, K*B)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    have h : |u i| ≤ K := (norm_le_pi_norm u i).trans hu
    have h' : |v i| ≤ B := (norm_le_pi_norm v i).trans hv
    exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  simp [mul_assoc]

theorem row_error {W : Fin r → κ → ℝ} {w : Fin r → ℤ}
    {b : κ → ℝ} {f q a : Fin r → ℝ} {c B : ℝ}
    (hk : ∀ i, |(w i:ℝ)| ≤ K) (htrans : ‖transposed W w‖ ≤ K)
    (hb : ‖b‖ ≤ B) (he : ∀ i, |c*f i-q i-(a i+pair (W i) b)| ≤ B) :
    |c*(∑ i, (w i:ℝ)*f i) - ((∑ i, (w i:ℝ)*q i)+
      (⌊∑ i, (w i:ℝ)*a i⌋:ℝ))| ≤ r*K*B+Fintype.card κ*K*B+1 := by
  let s := ∑ i, (w i:ℝ)*a i
  have h₁ := scalar_bound hk he
  have h₂ := pair_bound htrans hb
  have h₃ : |s-(⌊s⌋:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le s))]
    linarith [Int.lt_floor_add_one s]
  have h₄ : c*(∑ i, (w i:ℝ)*f i) - ((∑ i, (w i:ℝ)*q i)+(⌊s⌋:ℝ)) =
      (∑ i, (w i:ℝ)*(c*f i-q i-(a i+pair (W i) b)))+pair (transposed W w) b+
        (s-(⌊s⌋:ℝ)) := by
    rw [transpose_pair]
    simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      show ∀ i, (w i:ℝ)*(c*f i) = c*((w i:ℝ)*f i) by intro i; ring,← Finset.mul_sum]
    unfold s
    ring
  rw [h₄]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃)

/-- After multiplying the rows by a shared denominator, approximate the
orbit by integral polynomials, a row of a common linear map, and an
arbitrary constant. No height bound on the constant is needed. -/
def Approximation (A : System M r t U) (W : Fin r → κ → ℝ) (g : (ι → ℝ) → M.G)
    (S : Set (ι → ℝ)) (d : ℕ) : Prop :=
  ∃ (q : Fin r → MvPolynomial ι ℤ) (a : Fin r → ℝ) (b : (ι → ℝ) → κ → ℝ),
    (∀ i, (q i).totalDegree ≤ t) ∧ ∀ x ∈ S, ‖b x‖ ≤ U ∧
    ∀ i, |(d:ℝ)*(A.row i).value (g x) - eval₂Hom (Int.castRingHom ℝ) x (q i)
      - (a i+pair (W i) (b x))| ≤ U

theorem Approximation.horizontal {A : System M r t U} {W : Fin r → κ → ℝ}
    {g : (ι → ℝ) → M.G} {S : Set (ι → ℝ)} (h : Approximation A W g S d)
    {w : Fin r → ℤ} (hw : w ≠ 0) (hk : ∀ i, |(w i:ℝ)| ≤ K)
    (htrans : ‖transposed W w‖ ≤ K)
    (hn : r*K*U+Fintype.card κ*K*U+1 ≤ (N:ℝ)) :
    ∃ f : HorizontalForm M t N, Horizontal.Relation t (fun x => f.value (g x)) S d N := by
  have hK := (norm_nonneg _).trans htrans
  have hn' : r*K*U ≤ (N:ℝ) := by
    linarith [show 0 ≤ (Fintype.card κ:ℝ)*K*U by positivity]
  obtain ⟨q,a,b,hq,hb⟩ := h
  refine ⟨A.form hw hk hn',combine w q + C ⌊∑ i, (w i:ℝ)*a i⌋,?_,?_⟩
  · exact (totalDegree_add ..).trans (max_le (degree w hq) (by rw [totalDegree_C]; omega))
  intro x hx
  dsimp only
  rw [System.value,map_add,evaluate,eval₂Hom_C]
  exact (row_error hk htrans (hb x hx).1 (hb x hx).2).trans hn

end HorizontalRows
end SarnakK.PrimeTransfer
