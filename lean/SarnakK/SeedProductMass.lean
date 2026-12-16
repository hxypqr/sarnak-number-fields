module

public import SarnakK.SeedProductLabels

/-!
# Normalization of the product family

Separate the reciprocal norm of the fixed denominator and take the
large-prime sum last. Uniform bounds for those inner sums compare the
normalization directly to the m-th elementary symmetric mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem invNorm_mul (a b : 𝓞 K) : invNorm (a*b) = invNorm a * invNorm b := by
  rw [invNorm,invNorm,invNorm,← Ideal.span_singleton_mul_span_singleton,map_mul,
    Nat.cast_mul,mul_inv_rev,mul_comm]

theorem invNorm_prod (s : Finset (𝓞 K)) :
    invNorm (∏ i ∈ s, i) = ∏ i ∈ s, invNorm i := by
  induction s using Finset.induction_on with
  | empty => simp [invNorm,← Ideal.one_eq_top]
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,invNorm_mul,ih]

variable (D : ProductData K) (η : ProductIndex K → (𝓞 K)ˣ)

theorem ProductData.inv_value (u : ProductIndex K) :
    invNorm (D.value η u) = invNorm D.a * ((∏ i ∈ u.1, invNorm i) * invNorm u.2) := by
  have he : invNorm (D.value η u) = invNorm (D.raw u) := by
    rw [ProductData.value,invNorm,Ideal.span_singleton_mul_left_unit (η u).isUnit,invNorm]
  rw [he,ProductData.raw,invNorm_mul,invNorm_mul,invNorm_prod]

def ProductData.mass : ℝ :=
  invNorm D.a * ∑ F ∈ D.S.powersetCard D.m, (∏ i ∈ F, invNorm i) * ∑ r ∈ D.R F, invNorm r

theorem ProductData.mass_eq :
    ∑ d ∈ D.family η, invNorm d = D.mass := by
  rw [ProductData.family,sum_image (D.injOn η),ProductData.pairs,sum_sigma,ProductData.mass,mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun r _ => D.inv_value η ⟨F,r⟩

theorem ProductData.mass_lower {c : ℝ}
    (h : ∀ F ∈ D.S.powersetCard D.m, c ≤ ∑ r ∈ D.R F, invNorm r) :
    invNorm D.a * c * symMass D.S invNorm D.m ≤ D.mass := by
  rw [ProductData.mass,mul_assoc,symMass,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine sum_le_sum fun F hF => ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h F hF)
    (prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem ProductData.mass_pos {c b η₀ : ℝ} (hc : 0 < c) (hb : 0 < b)
    (h : ∀ F ∈ D.S.powersetCard D.m, c ≤ ∑ r ∈ D.R F, invNorm r)
    (he : ∀ i ∈ D.S, invNorm i ≤ η₀) (hη : 0 ≤ η₀)
    (hs : (D.m:ℝ) * (b+η₀) ≤ ∑ i ∈ D.S, invNorm i) : 0 < D.mass := by
  have ha : 0 < invNorm D.a := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp D.nz))))
  have hm := symMass_lower D.S invNorm
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) D.m he hη hb.le hs
  exact (mul_pos (mul_pos ha hc) ((pow_pos hb D.m).trans_le hm)).trans_le (D.mass_lower h)

end SarnakK.Seed
