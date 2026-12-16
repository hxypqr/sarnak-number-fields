module

public import SarnakK.RaisingBridgeDeficit

/-!
# Joint residue counts suffice for product domination

Each complete tuple of residues is charged only its actual sampled
mass. The pointwise upper bound factors against any product test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped Classical

variable {X D : Type} [Fintype X] [Fintype D] {R : D → Type} [∀ d, Fintype (R d)]
    (p : X → ℝ) (b : ∀ d, X → R d) (u : ∀ d, R d → ℝ) {H : ℝ}

theorem ProductDensity.of_joint
    (h : ∀ r : ∀ d, R d, (∑ x, if (fun d => b d x) = r then p x else 0) ≤ H * ∏ d, u d (r d)) :
    ProductDensity p b u H := by
  intro g hg h₁
  let f (r : ∀ d, R d) := ∏ d, g d (r d)
  let v (r : ∀ d, R d) := ∑ x, if (fun d => b d x) = r then p x else 0
  calc
    _ = ∑ r, v r * f r := by
      simp only [v,Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (∀ d, R d)))]
      simp [f]
    _ ≤ ∑ r, (H * ∏ d, u d (r d)) * f r :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (h r)
        (Finset.prod_nonneg fun d _ => hg d (r d))
    _ = _ := by
      simp only [f,mul_assoc,← Finset.mul_sum,← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun d y => u d y * g d y)]
      simp [h₁]

theorem ProductDensity.of_counts (M : ℝ) (hp : ∀ x, p x ≤ M)
    (h : ∀ r : ∀ d, R d,
      ((Finset.univ.filter (fun x => (fun d => b d x) = r)).card : ℝ) * M ≤
      H * ∏ d, u d (r d)) : ProductDensity p b u H := by
  refine ProductDensity.of_joint p b u fun r => ?_
  rw [← Finset.sum_filter]
  refine le_trans ?_ (h r)
  have he := Finset.sum_le_sum (s := Finset.univ.filter (fun x => (fun d => b d x) = r))
    fun x _ => hp x
  simpa only [Finset.sum_const,nsmul_eq_mul] using he

end SarnakK.PrimeTransfer
