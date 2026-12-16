module

public import SarnakK.KaiKPrimeZeta
public import SarnakK.KaiKEulerPairs
public import SarnakK.LatticeMean

/-!
# Uniform growth of the number-field Cramér model

All cutoffs up to N satisfy the same polylogarithmic pointwise estimate.
For the large primes the density of nonunits controls the local multiplier.
A fixed finite product absorbs the remaining primes.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology LocalFactor NumberField
open scoped Classical BigOperators

variable (K : Type) [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem primeModelFactor_unit (x : 𝓞 K) (p : ℕ) :
    |primeModelFactor K x p| ≤ |primeModelFactor K 1 p| := by
  by_cases hp : p.Prime
  · by_cases hx : IsUnit (reduceMod K p x) <;> simp [primeModelFactor,hp,bad,hx]
  simp [primeModelFactor,hp]

theorem primeModelFactor_large (x : 𝓞 K) {p : ℕ} (hp : p.Prime) (hl : 2*dK ≤ p) :
    |primeModelFactor K x p| ≤ (1 + 1/(p:ℝ))^(2*dK) := by
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  let u := density (ModRing K p)
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hhalf : (dK:ℝ)/p ≤ 1/2 := by
    rw [div_le_div_iff₀ hpos (by norm_num),one_mul,mul_comm]
    exact_mod_cast hl
  have hu : u ≤ (dK:ℝ)/p := density_le hp
    (PrimeClasses.Kai.cast_zero K p) (card_modRing K p)
  have hden : 0 < 1-u := by linarith
  refine (primeModelFactor_unit K x p).trans ?_
  have h₁ : |primeModelFactor K 1 p| = 1 / (1-u) := by
    simp only [primeModelFactor,dite_eq_left hp,map_one,bad,isUnit_one,not_true_eq_false,
      ite_false,sub_zero]
    exact abs_of_pos (one_div_pos.mpr hden)
  rw [h₁]
  refine le_trans ?_ (one_add_mul_le_pow
    (show -2 ≤ 1/(p:ℝ) by linarith [one_div_pos.mpr hpos]) (2*dK))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [show 2 * (dK:ℝ) * (1/p) = 2 * ((dK:ℝ)/p) by ring,div_le_iff₀ hden]
  nlinarith [mul_nonneg (show 0 ≤ (dK:ℝ)/p by positivity)
    (sub_nonneg.mpr (hu.trans hhalf))]

def smallPrimeConstant :=
  |(dedekindZeta_residue K)⁻¹| *
    ∏ p ∈ Finset.range (2*dK), (1 + |primeModelFactor K 1 p|)

theorem smallPrimeConstant_nonneg : 0 ≤ smallPrimeConstant K :=
  mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

theorem primeModel_product_bound (q : ℕ) (x : 𝓞 K) :
    |primeModel K q x| ≤ smallPrimeConstant K *
      (∏ p ∈ Finset.range (q+1) with p.Prime, (1 + 1/(p:ℝ)))^(2*dK) := by
  let S := (Finset.range (q+1)).filter Nat.Prime
  have hs : (∏ p ∈ S, |primeModelFactor K x p|) =
      ∏ p ∈ Finset.range (q+1), |primeModelFactor K x p| := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hx => ?_
    have hn : ¬ p.Prime := fun h => hx (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [primeModelFactor,hn]
  rw [primeModel,abs_mul,Finset.abs_prod,← hs,smallPrimeConstant,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p < 2*dK)]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => by positivity)
  · refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le₀
      (s := S.filter (fun p => p < 2*dK)) (fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (abs_nonneg _)))
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun p _ => (primeModelFactor_unit K x p).trans (le_add_of_nonneg_left zero_le_one)
  · rw [← Finset.prod_pow]
    refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.filter_subset (fun p => ¬ p < 2*dK) S) (fun _ _ => by positivity)
      (fun _ _ _ => one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    obtain ⟨hp',hl⟩ := Finset.mem_filter.mp hp
    exact primeModelFactor_large K x (Finset.mem_filter.mp hp').2 (not_lt.mp hl)

theorem primeModel_polylog :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q ≤ N → ∀ x : 𝓞 K,
      |primeModel K q x| ≤ Real.log (N:ℝ)^k := by
  refine ⟨3*(2*dK)+1,?_⟩
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [finite_euler_log_bound,
    hl.eventually (eventually_ge_atTop (smallPrimeConstant K * 2^(3*(2*dK)))),
    hl.eventually (eventually_ge_atTop 0)] with N hN hc hn q hq x
  have hp (p : ℕ) (h : p ∈ (Finset.range (q+1)).filter Nat.Prime) : p.Prime ∧ p ≤ N := by
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp h
    exact ⟨hp,(Nat.le_of_lt_succ (Finset.mem_range.mp hr)).trans hq⟩
  refine (primeModel_product_bound K q x).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) (hN _ hp) _)
    (smallPrimeConstant_nonneg K)).trans ?_)
  rw [← pow_mul,mul_pow,← mul_assoc,pow_succ (Real.log _),mul_comm (Real.log _ ^ _)]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hn _)

end SarnakK
