module

public import SarnakK.UnscaledApproximation

/-!
# Placing a translated progression after two substitutions

The loss of radius is controlled by a multiple of the common product
and by the entries of its multiplication matrix in the integral basis.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open scoped NumberField BigOperators

variable {R ι : Type} [CommRing R] [Fintype ι]

theorem direction_image (b : Module.Basis ι ℤ R) (a : R) {B : ℤ} (_hb : 0 ≤ B)
    (ha : ∀ i j, |b.equivFun (a * b j) i| ≤ B)
    {d : ℕ} (v : ι → ℕ) (hv : ∀ i, v i ≤ d) (i : ι) :
    |b.equivFun (a * testDirection b v) i| ≤ Fintype.card ι * ((d : ℤ) * B) := by
  unfold testDirection
  rw [Finset.mul_sum, map_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : ι, (d : ℤ) * B := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : a * (v j • b j) = v j • (a * b j) := by
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
      rw [he, map_nsmul, Pi.smul_apply, nsmul_eq_mul, abs_mul,
        abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul (Int.ofNat_le.mpr (hv j)) (ha i j) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem common_grid (b : Module.Basis ι ℤ R) (c a : R) {r : ℕ}
    (hr : 0 < r) (ha : a ∣ (r : R)) {B L : ℤ} (hb : 0 ≤ B)
    (hm : ∀ i j, |b.equivFun (a * b j) i| ≤ B)
    {d k : ℕ} (hL : (r : ℤ) + ((d : ℤ) * k) * (Fintype.card ι * ((d : ℤ) * B)) ≤ L) :
    ∃ z : R, ∀ v : ι → ℕ, (∀ i, v i ≤ d) → ∀ n : ℕ, n ≤ d →
      coordBox b c L (a * (z + n • ((k : R) * testDirection b v))) := by
  obtain ⟨w,hw,hw'⟩ := rounded_multiple hr b c
  obtain ⟨z,hz⟩ := ha.trans hw
  refine ⟨z,?_⟩
  intro v hv n hn i
  have hbase : |b.equivFun w i - b.equivFun c i| ≤ (r : ℤ) := by
    rw [abs_sub_comm]
    exact (hw' i).le
  have hdir := direction_image b a hb hm v hv i
  have he : a * (z + n • ((k : R) * testDirection b v)) =
      w + (n*k) • (a * testDirection b v) := by
    rw [hz, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [he]
  change |b.equivFun (w + (n*k) • (a * testDirection b v)) i - b.equivFun c i| ≤ L
  rw [map_add, Pi.add_apply, map_nsmul, Pi.smul_apply, nsmul_eq_mul, add_sub_right_comm]
  refine (abs_add_le _ _).trans (le_trans (add_le_add hbase ?_) hL)
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (Int.natCast_nonneg k))
    hdir (abs_nonneg _) (by positivity)

end SarnakK.Forms
