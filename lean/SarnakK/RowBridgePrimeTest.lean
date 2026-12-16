module

public import SarnakK.RowBridgeWeight
public import SarnakK.RowBridgeDependent
public import SarnakK.ResidueObservation

/-!
# Uniform comparison for the top primes, including an omitted prime
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I J : Type} [Fintype V]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}
variable (r : ∀ i, V → Z i) (α : I → ℝ) (w f : V → ℝ)

def primeDensity (z : ∀ i, Z i) (v : V) : ℝ :=
  ∑ i, α i * residueHit r i (z i) v

def primeEntry (i : I) (a : Z i) : ℝ :=
  ∑ v, w v * f v * (α i * residueHit r i a v)

omit [Fintype I] [DecidableEq I] [∀ i, Nonempty (Z i)] in
theorem primeEntry_range (i : I) (a : Z i) (hr : α i = 0 ∨ Function.Injective (r i))
    (hw : ∀ v, 0 ≤ w v) (hf : ∀ v, 0 ≤ f v) (h₄ : ∀ v, f v ≤ 4) (ha : 0 ≤ α i)
    (hb₀ : 0 ≤ b) (hb : ∀ v, w v * (α i * Fintype.card (Z i)) ≤ b) :
    0 ≤ primeEntry r α w f i a ∧ primeEntry r α w f i a ≤ 4*b := by
  constructor
  · refine Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hw v) (hf v)) (mul_nonneg ha ?_)
    unfold residueHit
    split <;> positivity
  unfold primeEntry
  rcases hr with he|hinj
  · simpa [he] using (show 0 ≤ 4*b by positivity)
  by_cases hx : ∃ v, a = r i v
  · obtain ⟨v,rfl⟩ := hx
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
    · rw [residueHit,ite_eq_left rfl,mul_right_comm,mul_comm 4]
      exact mul_le_mul (hb v) (h₄ v) (hf v) hb₀
    · intro x _ hx
      rw [residueHit,ite_eq_right (hinj.ne (Ne.symm hx)),mul_zero,mul_zero]
  · push Not at hx
    simpa [residueHit,hx] using (show 0 ≤ 4*b by positivity)

omit [Fintype I] [DecidableEq I] in
theorem primeEntry_mean (i : I) :
    (𝔼 a, primeEntry r α w f i a) = ∑ v, w v * f v * α i := by
  simp only [primeEntry,Finset.expect_sum_comm,← Finset.mul_expect,residueHit_mean,mul_one]

omit [DecidableEq I] in
theorem primeEntry_centred (z : ∀ i, Z i) :
    rowChange w (primeDensity r α z) f = separateSum (primeEntry r α w f) z +
      rowChange w (fun _ => ∑ i, α i) f := by
  unfold separateSum
  simp only [primeEntry_mean]
  unfold primeEntry rowChange
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  unfold primeDensity
  ring

set_option maxHeartbeats 900000 in
theorem adaptive_primes (F : J → V → ℝ)
    (hr : ∀ i, α i = 0 ∨ Function.Injective (r i))
    (hw : ∀ v, 0 ≤ w v) (hf : ∀ j v, 0 ≤ F j v) (h₄ : ∀ j v, F j v ≤ 4)
    (ha : ∀ i, 0 ≤ α i) (hm : (∑ i, α i) ≤ 1)
    (hb₀ : 0 ≤ b) (hb : ∀ v i, w v * (α i * Fintype.card (Z i)) ≤ b)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2) (pick : (∀ i, Z i) → J) :
    (𝔼 z, |rowChange w (primeDensity r α z) (F (pick z))|) ≤
      (Real.log (2 * Fintype.card J) + 2*t^2*(4*b)*(4*∑ v, w v)) / t +
        4 * (1 - ∑ i, α i) * ∑ v, w v := by
  let g (j : J) := primeEntry r α w (F j)
  let m (i : I) := 4 * (∑ v, w v) * α i
  have h (j i a) : 0 ≤ g j i a ∧ g j i a ≤ 4*b :=
    primeEntry_range r α w (F j) i a (hr i) hw (hf j) (h₄ j) (ha i) hb₀ (fun v => hb v i)
  have h₁ (j i a) : |g j i a| ≤ 4*b := by rw [abs_of_nonneg (h j i a).1]; exact (h j i a).2
  have h₂ (j i) : (𝔼 a, |g j i a|) ≤ m i := by
    simp only [abs_of_nonneg (h j i _).1]
    unfold g m
    rw [primeEntry_mean,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₄ j v) (hw v)) (ha i)
  have he := separateSum_max g m h₁ h₂ ht hs pick
  have hmass : (∑ i, m i) ≤ 4 * ∑ v, w v := by
    unfold m
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => hw v)) hm
  have h₃ := he.trans (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2*t^2*(4*b)))) ht.le)
  let C := 4 * (1 - ∑ i, α i) * ∑ v, w v
  refine le_trans ?_ (add_le_add h₃ (le_refl C))
  rw [← Fintype.expect_const (ι := ∀ i, Z i) C,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => ?_
  rw [primeEntry_centred]
  have h₄' : |(∑ i, α i) - 1| ≤ 1 - ∑ i, α i := by
    rw [abs_of_nonpos (sub_nonpos.mpr hm),neg_sub]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (rowChange_bound _ _ _ hw
    (hf _) (h₄ _) (sub_nonneg.mpr hm) (fun _ => h₄')))

end SarnakK.RecordFit
