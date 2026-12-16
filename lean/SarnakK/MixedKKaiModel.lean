module

public import SarnakK.MixedKKaiSubsets
public import SarnakK.MixedKKaiAccount
public import SarnakK.KaiKSurviveModel

/-!
# Cramér counts with a moving cutoff and a moving CRT modulus

The componentwise congruences are sieved on the sublattice of the class.
A locally obstructed class has zero count and zero predicted main term.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


theorem survival_product (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)
    (P : Finset ℕ) :
    |∏ p ∈ P, (1-a K w S b p)| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  obtain ⟨hl,hu⟩ := a_mem K w S b p
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_le_self _ hl

theorem cramer_bound_at (e : Coordinates K) {N R : ℕ} (hN : 0 < N)
    (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)
    (hw : w ≤ cutoff R) (hw' : (classModulus w:ℝ) ≤ cutoff R+2)
    (hsize : ((cutoff R:ℝ)+2)^(depth R+1)*(m+1) < N)
    (A k j : ℕ) (hL : 1 ≤ Real.log (N:ℝ))
    (hM : |primeModel K (cutoff R) 1| ≤ Real.log (N:ℝ)^k)
    (hF : ∀ a : ℕ → ℝ, (∀ p ∈ sievePrimes (cutoff R), a p ≤ (↑(S.card*dK):ℝ)/p) →
      Real.exp (2 * ∑ p ∈ sievePrimes (cutoff R), a p) ≤ Real.log (N:ℝ)^j)
    {C : ℝ} (hC : 0 < C)
    (ht : |eulerTail K S (cutoff R)-1| ≤ C / cutoff R)
    (hQ : Real.log (N:ℝ)^(k*S.card+j+A+1) ≤ cutoff R)
    (hδ : truncation R * Real.log (N:ℝ)^(k*S.card+j+A+1) ≤ N)
    (hlarge : volume.real (cubeBody dK m)*(loss dK m+2+C) ≤ Real.log (N:ℝ)) :
    |weighted (centredBox e N) w S b (primeModel K (cutoff R)) - mainValue e w S b N| ≤
      (Real.log (N:ℝ)^A)⁻¹ * (classScale N:ℝ)^(dK*(m+1)) := by
  let P := sievePrimes (cutoff R)
  let U := latticeDomain K (centredBox e N) w b
  let V := volume.real (classBody e w b N)
  let W := ∏ p ∈ P, (1 - a K w S b p)
  let Z := ∑ z ∈ U, ∏ p ∈ P, survive K w S b p (modCube K p z)
  let M := (primeModel K (cutoff R) 1)^S.card
  rw [weighted_primeModel K, mainValue_primeModel e w S b N hw]
  change |M*Z - M*(V*W)*eulerTail K S (cutoff R)| ≤ _
  have hL₀ := zero_lt_one.trans_le hL
  by_cases h : ∃ p ∈ P, (∀ y, survive K w S b p y = 0) ∧ a K w S b p = 1
  · obtain ⟨p,hp,hz,ha⟩ := h
    have hW : W = 0 := Finset.prod_eq_zero hp (sub_eq_zero.mpr ha.symm)
    have hZ : Z = 0 := Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero hp (hz _)
    rw [hW,hZ,mul_zero,mul_zero,mul_zero,zero_mul,sub_zero,abs_zero]
    positivity
  have h₁ := hF (a K w S b) (fun p hp => (a_cases K w S b (mem_sieve hp).1).resolve_left
    (fun h' => h ⟨p,hp,h'⟩))
  have hv : 0 ≤ V := measureReal_nonneg
  have hs := sieved_error e w S b hw' hsize
  refine (combine_errors hv (survival_product w S b P) hs ht (M:=M)).trans ?_
  have hM' : |M| ≤ Real.log (N:ℝ)^(k*S.card) := by
    rw [pow_mul,show M = _ from rfl,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hM _
  exact absorb_sieve_at (R:=R) (k*S.card) j A measureReal_nonneg hC.le (loss_nonneg dK m)
    hN (by positivity) hv (class_volume_le e w b hN) hL hM' h₁ hQ hδ hlarge

theorem cramer_bound (e : Coordinates K) {N : ℕ} (hN : 0 < N)
    (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)
    (hw : w ≤ cutoff N) (hw' : (classModulus w:ℝ) ≤ cutoff N+2)
    (hsize : ((cutoff N:ℝ)+2)^(depth N+1)*(m+1) < N)
    (A k j : ℕ) (hL : 1 ≤ Real.log (N:ℝ))
    (hM : |primeModel K (cutoff N) 1| ≤ Real.log (N:ℝ)^k)
    (hF : ∀ a : ℕ → ℝ, (∀ p ∈ sievePrimes (cutoff N), a p ≤ (↑(S.card*dK):ℝ)/p) →
      Real.exp (2 * ∑ p ∈ sievePrimes (cutoff N), a p) ≤ Real.log (N:ℝ)^j)
    {C : ℝ} (hC : 0 < C)
    (ht : |eulerTail K S (cutoff N)-1| ≤ C / cutoff N)
    (hQ : Real.log (N:ℝ)^(k*S.card+j+A+1) ≤ cutoff N)
    (hδ : truncation N * Real.log (N:ℝ)^(k*S.card+j+A+1) ≤ N)
    (hlarge : volume.real (cubeBody dK m)*(loss dK m+2+C) ≤ Real.log (N:ℝ)) :
    |weighted (centredBox e N) w S b (primeModel K (cutoff N)) - mainValue e w S b N| ≤
      (Real.log (N:ℝ)^A)⁻¹ * (classScale N:ℝ)^(dK*(m+1)) :=
  cramer_bound_at (R:=N) e hN w S b hw hw' hsize A k j hL hM hF hC ht hQ hδ hlarge

theorem cramer_eventually (e : Coordinates K) (A : ℕ) (S : Finset (Finset (Fin m))) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ, 2 ≤ w → (classModulus w:ℝ) ≤ 2*Real.log (N:ℝ) →
      ∀ b : CubeSpace (𝓞 K) m,
      |weighted (centredBox e N) w S b (primeModel K (cutoff N)) - mainValue e w S b N| ≤
        (Real.log (N:ℝ)^A)⁻¹ * (classScale N:ℝ)^(dK*(m+1)) := by
  obtain ⟨k,hk⟩ := primeModel_polylog K
  obtain ⟨j,hj⟩ := sieve_exp_polylog (S.card*dK)
  obtain ⟨C,hC,ht⟩ := eulerTail_rate K m
  filter_upwards [eventually_gt_atTop 0,sieve_room m,cutoff_le,hk,hj,
    cutoff_tendsto.eventually ht,cutoff_room (k*S.card+j+A+1),
    logN_tendsto.eventually (eventually_ge_atTop 1),
    logN_tendsto.eventually (eventually_ge_atTop
      (volume.real (cubeBody dK m)*(loss dK m+2+C)))] with N hN hr hq hk' hj' ht' hδ hL hlarge
  intro w hw hq' b
  obtain ⟨hw₀,hw₁⟩ := hr.2 w hw hq'
  exact cramer_bound e hN w S b hw₀ hw₁ hr.1 A k j hL (hk' _ hq 1)
    (hj' _ fun p hp => ⟨(mem_sieve hp).1,(mem_sieve hp).2.trans hq⟩)
    hC (ht' S) hδ.1 hδ.2 hlarge

theorem cramer_counts (e : Coordinates K) :
    ModelCounts e (fun N => primeModel K (cutoff N)) := by
  intro m _ A
  filter_upwards [eventually_all.mpr (fun S : Finset (Finset (Fin m)) =>
    cramer_eventually e A S)] with N hN w hw hq b _ S
  exact hN S w hw hq b

end SarnakK.PrimeClasses.Kai
