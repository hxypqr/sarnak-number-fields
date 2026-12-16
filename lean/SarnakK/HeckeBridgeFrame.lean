module

public import SarnakK.HeckeBridgeWindow
public import SarnakK.HeckeBridgeProfiles

/-!
# Arithmetic estimates for one whole band in the annular lift

The grid side may be any power of two. Neither the weight estimate
nor the threshold for the product of the residue alphabets depends
on that power.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K

theorem BallSupply.mass_product_bound :
    ∀ᶠ i : ℕ in atTop, ∀ Y : ℝ, gridRadius K i ≤ Y →
      (∏ d : ↥(A.T (2^i)), OrdinaryLaw.mass d.val) ≤ Y^dK := by
  obtain ⟨c,hc,ht⟩ := A.count
  have h : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ht' : Tendsto (fun i : ℕ => ((2^i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h
  filter_upwards [h.eventually ((tendsto_order.mp ht).2 (c+1) (by linarith)),
    ht'.eventually (eventually_ge_atTop (c+1))] with i hsum hi
  intro Y hY
  have hp (d : ↥(A.T (2^i))) : 0 < OrdinaryLaw.mass d.val :=
    OrdinaryLaw.mass_pos (prime_sign (A.bounds _ d.val d.property).1).1
  have hm : 0 < ∏ d : ↥(A.T (2^i)), OrdinaryLaw.mass d.val :=
    Finset.prod_pos fun d _ => hp d
  have hy : 1 ≤ Y := (Real.one_le_exp (by positivity)).trans hY
  have hd : 1 ≤ dK := Module.finrank_pos
  refine le_trans ?_ (by simpa only [pow_one] using pow_le_pow_right₀ hy hd)
  refine le_trans ?_ hY
  rw [gridRadius,← Real.log_le_iff_le_exp hm,Real.log_prod (fun d _ => (hp d).ne')]
  have hs := ((div_lt_iff₀ (by positivity : 0 < ((2^i : ℕ) : ℝ)^dK)).mp hsum).le
  rw [← Finset.sum_coe_sort (A.T (2^i))] at hs
  refine hs.trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hi (by positivity)

theorem BallSupply.dyadic_away :
    ∀ᶠ i : ℕ in atTop, ∀ m : ℕ, ∀ p ∈ A.T (2^i),
      ((2^m : ℕ) : 𝓞 K) ∉ Ideal.span {p} := by
  have hd : 1 ≤ dK := Module.finrank_pos
  have h : Tendsto (fun i : ℕ => ((2^i : ℕ) : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))
  let u := (Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) : ℝ)
  filter_upwards [h.eventually (eventually_gt_atTop (2*u+1))] with i hi
  intro m p hp hm
  rw [Nat.cast_pow,Nat.cast_ofNat] at hm
  have hu : 0 ≤ u := Nat.cast_nonneg _
  change 2*u+1 < ((2^i : ℕ) : ℝ) at hi
  have h₁ : (1:ℝ) ≤ ((2^i : ℕ) : ℝ) := by linarith
  have hs : ((2^i : ℕ) : ℝ) ≤ ((2^i : ℕ) : ℝ)^dK := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ hd
  have hlt : u < (Ideal.absNorm (Ideal.span {p}) : ℝ) := by
    linarith only [hs,hi,hu,(A.bounds _ p hp).2.1]
  exact away_of_small 2 (by norm_num) (Nat.cast_lt.mp hlt)
    ((Ideal.isPrime_of_prime (A.bounds _ p hp).1).mem_of_pow_mem m hm)

theorem BallSupply.frame :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ i : ℕ in atTop,
      let P := A.T (2^i)
      P.Nonempty ∧
      (∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p) ∧
      2 / (P.card : ℝ) ≤ J * ((i:ℝ)+1) / ((2^i : ℕ) : ℝ)^dK ∧
      (∀ h : ℕ, (∃ m : ℕ, h = 2^m) → ∀ d : ↥P,
        ((2^i*h : ℕ) : 𝓞 K) ∉ Ideal.span {d.val}) ∧
      ∀ Y : ℝ, gridRadius K i ≤ Y → (∏ d : ↥P, OrdinaryLaw.mass d.val) ≤ Y^dK := by
  obtain ⟨c,hc,ht⟩ := A.dyadic_lower
  refine ⟨2/(c*(3/4)),by positivity,?_⟩
  filter_upwards [ht,A.dyadic_away,A.mass_product_bound] with i hi ha hm
  have hcell : A.Cell i A.r c (A.T (2^i)) :=
    ⟨Finset.Subset.refl _,hi.1,hi.2,1,Metric.mem_ball_self A.pos,
      fun p hp => Metric.mem_ball.mp ((A.full _ p).mp hp).2.2⟩
  refine ⟨hi.1,hcell.comparable,?_,?_,hm⟩
  · have hn : 0 < ((A.T (2^i)).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hi.1)
    rw [div_le_div_iff₀ hn (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm i,pow_mul]
    linarith only [hcell.card_lower]
  · rintro _ ⟨m,rfl⟩ d
    rw [← pow_add]
    exact ha _ d.val d.property

end SarnakK.Hecke
