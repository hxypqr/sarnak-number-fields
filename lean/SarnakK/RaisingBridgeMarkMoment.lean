module

public import SarnakK.RaisingBridgeDivisorShift
public import SarnakK.MarkedJensen

/-!
# Uniform first absolute moment for ordered marks

After one divisor shift each lower term has coefficient exactly its
normalized reciprocal prime weight. Iteration incurs no power of the
inverse cell mass. The second family may have arbitrary real weights.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {A : BallSupply K} {P : Finset (𝓞 K)} {i u : ℕ}
    {L X : ℝ} {W : 𝓞 K → ℂ}

set_option maxHeartbeats 1200000 in
theorem mark_abs_shift (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hw : ∀ p ∈ P, ∀ m, W (p*m) = W m) (j : ℕ) :
    ∑ x ∈ annulus K (2*L) X, ‖W x * orderedMass P (j+1) x‖ / ‖normN x‖ ≤
      ∑ y ∈ annulus K (4*L) (X / ((2^i : ℕ) : ℝ)), ‖W y * orderedMass P j y‖ / ‖normN y‖ := by
  let S := annulus K (2*L) X
  let T := annulus K (4*L) (X / ((2^i : ℕ) : ℝ))
  let F (x : 𝓞 K) := ‖W x * orderedMass P j x‖
  let G (p x : 𝓞 K) := (if p ∣ x then F (quotient p x) else 0) / ‖normN x‖
  have hprime : ∀ p ∈ P, Prime (Ideal.span {p}) := fun p h => (A.bounds _ p (hp h)).1
  have hmass := realMass_pos hn hprime
  have hnorm : ‖mass P‖ = realMass P := by
    rw [← realMass_cast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmass]
  calc
    _ ≤ ∑ x ∈ S, ∑ p ∈ P, (realMass P)⁻¹ * G p x := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [orderedMass,Finset.mul_sum]
      refine ((div_le_div_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _))).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun p h => ?_
      unfold G
      by_cases hd : p ∣ x
      · obtain ⟨y,rfl⟩ := hd
        rw [ite_eq_left (dvd_mul_right p y),ite_eq_left (dvd_mul_right p y),
          quotient_mul (prime_sign (hprime p h)).1,hw p h,← mul_div_assoc,norm_div,hnorm]
        unfold F
        exact le_of_eq (by ring)
      simp [hd]
    _ ≤ ∑ p ∈ P, primeWeight P p * ∑ y ∈ T, F y / ‖normN y‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p h => ?_
      rw [← Finset.mul_sum]
      have hs := divisor_shift (X := X) (by positivity) hL (hprime p h)
        (A.scaled _ p (hp h)) F (fun x => norm_nonneg _)
      refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hmass.le)).trans_eq ?_
      rw [primeWeight,mul_inv,← mul_assoc,one_div,
        show ‖normN p‖ = OrdinaryLaw.mass p by rw [normN,Complex.norm_natCast]; rfl]
    _ = _ := by rw [← Finset.sum_mul,primeWeight_sum hn hprime,one_mul]

theorem weighted_mass_annulus (hL : 0 < L) (hp : P ⊆ A.T (2^i))
    (hn : P.Nonempty) (hi : i < u) (b : 𝓞 K → ℝ) (j : ℕ) :
    ∑ x ∈ annulus K (2*L) X,
        ‖weightedMark (A.T (2^u)) b x * orderedMass P j x‖ / ‖normN x‖ ≤
      (∑ q ∈ A.T (2^u), |b q| / ‖normN q‖) *
        harmonicMoment (annulus K (4*(2^j*L)) (X/((2^i : ℕ) : ℝ)^j/((2^u : ℕ) : ℝ)))
          (fun _ => 1) := by
  induction j generalizing L X with
  | zero =>
    simp only [orderedMass,mul_one,pow_zero,one_mul,div_one]
    exact weighted_mass_bottom hL u b
  | succ j ih =>
    have hw : ∀ p ∈ P, ∀ m, weightedMark (A.T (2^u)) b (p*m) =
        weightedMark (A.T (2^u)) b m := by
      intro p h
      refine weightedMark_mul _ _ (fun q hq => (A.bounds _ q hq).1)
        (A.bounds _ p (hp h)).1 ?_
      intro q hq he
      exact hi.ne (dyadic_ideal_unique A.T A.inj A.bounds i u p (hp h) q hq he.symm).1
    refine (mark_abs_shift hL hp hn hw j).trans ?_
    rw [pow_succ (2:ℝ),mul_assoc (2^j:ℝ),pow_succ' (((2^i : ℕ) : ℝ)),← div_div]
    have h := ih (X := X/((2^i : ℕ) : ℝ)) (L := 2*L) (by positivity)
    rw [← mul_assoc (2:ℝ) 2 L,show (2:ℝ)*2=4 by norm_num] at h
    exact h

end SarnakK.PrimeTransfer
