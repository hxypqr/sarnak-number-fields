module

public import SarnakK.RealizeKPairSmall

/-!
# Clearing an integer-valued polynomial independently of its numerator

All denominators are bounded by the interpolation operators on the
fixed degree grid. Taking a factorial here only depends on dimension
and degree, never on the variable height or orbit coefficients.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev MvPolynomial NumberField Lifting OrdinaryLaw
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r : ℕ}

theorem integral_approx (I : Type) [Fintype I] (r : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ P : MvPolynomial I ℝ, P.totalDegree ≤ r →
      (∀ x : I → ℝ, (∀ i, ∃ n : ℕ, n ≤ r ∧ x i = n) → ∃ z : ℤ, eval x P = z) →
      ∃ Q : MvPolynomial I ℤ, Q.totalDegree ≤ r ∧
        ∀ x, (d:ℝ) * eval x P = eval₂Hom (Int.castRingHom ℝ) x Q := by
  obtain ⟨Ω,hΩ,v,q,hv,hq⟩ := integer_interpolation I r
  choose B hB using fun a => PolySize.bound (q a)
  let d := (∏ a, B a).factorial
  refine ⟨d,Nat.factorial_pos _,?_⟩
  intro P hp hi
  obtain ⟨p,hp'⟩ := integer_grid_lift I r P hp hi
  have hdeg : p.totalDegree ≤ r := by
    apply Finset.sup_le
    intro m hm
    refine (le_totalDegree (p := P) ?_).trans hp
    rw [← hp',mem_support_iff,coeff_map]
    exact (map_ne_zero (algebraMap ℚ ℝ)).mpr (mem_support_iff.mp hm)
  have hint (a : Ω) : ∃ z : ℤ, eval (v a) p = z := by
    obtain ⟨z,hz⟩ := hi (algebraMap ℚ ℝ ∘ v a) (by
      intro i
      obtain ⟨n,hn,he⟩ := hv a i
      exact ⟨n,hn,by simp [he]⟩)
    rw [← hp',eval_map] at hz
    exact ⟨z,(algebraMap ℚ ℝ).injective (by rw [eval₂_comp,hz,map_intCast])⟩
  choose z he using hint
  have hden (m : I →₀ ℕ) : (p.coeff m).den ∣ d := by
    apply Nat.dvd_factorial (Rat.den_pos _)
    rw [hq p hdeg,coeff_sum]
    simp only [he,coeff_C_mul]
    exact (rational_sum_den _ _ _).trans (Finset.prod_le_prod fun a _ => (hB a).den m)
  let c (m : I →₀ ℕ) : ℤ := (↑(d / (p.coeff m).den):ℤ) * (p.coeff m).num
  have hh (m) : (c m:ℝ) = (d:ℝ) * P.coeff m := by
    let k := d / (p.coeff m).den
    have hq' : (k:ℚ) * (p.coeff m).num = d * p.coeff m := by
      rw [← Rat.den_mul_eq_num,← mul_assoc,← Nat.cast_mul,
        show k * (p.coeff m).den = d from Nat.div_mul_cancel (hden m)]
    rw [← hp',coeff_map]
    simpa only [map_mul,map_natCast,map_intCast,Int.cast_mul,Int.cast_natCast,c,k] using
      congrArg (algebraMap ℚ ℝ) hq'
  let Q := ∑ m ∈ P.support, monomial m (c m)
  have hmap : MvPolynomial.map (Int.castRingHom ℝ) Q = C (d:ℝ) * P := by
    ext m
    rw [coeff_map,coeff_C_mul]
    unfold Q
    rw [coeff_sum]
    simp only [coeff_monomial,Finset.sum_ite_eq']
    split
    · exact hh m
    next hm => rw [not_ne_iff.mp (mt mem_support_iff.mpr hm),mul_zero,map_zero]
  refine ⟨Q,totalDegree_finsetSum_le fun m hm =>
    (totalDegree_monomial_le _ _).trans ((le_totalDegree hm).trans hp),?_⟩
  intro x
  change _ = Q.eval₂ (Int.castRingHom ℝ) x
  rw [← eval_map,hmap,map_mul,eval_C]

def fixedDen (n r : ℕ) := (integral_approx (Fin n) r).choose

theorem fixedDen_pos (n r : ℕ) : 0 < fixedDen n r :=
  (integral_approx (Fin n) r).choose_spec.1

end SarnakK.PrimeTransfer.MarkWave.NilPair
