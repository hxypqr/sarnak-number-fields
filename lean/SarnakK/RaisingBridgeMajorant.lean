module

public import SarnakK.RaisingBridgeMultiplicity
public import SarnakK.RaisingBridgeDivisorShift

/-!
# Lowering an ordered mark against a positive majorant

The accompanying factor only needs a common bound after each
prime substitution. This allows another ordered density supported
on the same prime window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

namespace Ordered

variable {P : Finset (𝓞 K)} {J : ℕ}

open Hecke
variable {A : BallSupply K} {i : ℕ} {L X : ℝ} {F G : 𝓞 K → ℝ}

def moment (L X : ℝ) (F : 𝓞 K → ℝ) :=
  ∑ x ∈ annulus K L X, F x / ‖normN x‖

theorem moment_mono (L X : ℝ) (h : ∀ x, F x ≤ G x) : moment L X F ≤ moment L X G :=
  Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right (h x) (norm_nonneg _)

theorem moment_add (L X : ℝ) (F G : 𝓞 K → ℝ) :
    moment L X (fun x => F x+G x) = moment L X F + moment L X G := by
  simp only [moment,add_div,Finset.sum_add_distrib]

theorem moment_mul (L X c : ℝ) (F : 𝓞 K → ℝ) :
    moment L X (fun x => c*F x) = c*moment L X F := by
  simp only [moment,Finset.mul_sum,mul_div_assoc]

theorem shift_majorant (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hG : ∀ m, 0 ≤ G m) (hF : ∀ p ∈ P, ∀ m, F (p*m) ≤ G m) (J : ℕ) :
    moment L X (fun x => ‖orderedMass P (J+1) x‖ * F x) ≤
      moment (2*L) (X/((2^i : ℕ) : ℝ)) (fun m => ‖orderedMass P J m‖ * G m) := by
  let T := annulus K (2*L) (X/((2^i : ℕ) : ℝ))
  let W (x : 𝓞 K) := ‖orderedMass P J x‖ * G x
  let f (p x : 𝓞 K) := (if p ∣ x then W (quotient p x) else 0) / ‖normN x‖
  have hpr : ∀ p ∈ P, Prime (Ideal.span {p}) := fun p h => (A.bounds _ p (hp h)).1
  have hm := realMass_pos hn hpr
  calc
    _ ≤ ∑ x ∈ annulus K L X, ∑ p ∈ P, (realMass P)⁻¹ * f p x := by
      refine Finset.sum_le_sum fun x _ => ?_
      dsimp only
      rw [norm_succ,Finset.sum_mul,Finset.sum_div]
      refine Finset.sum_le_sum fun p h => ?_
      by_cases hd : p ∣ x
      · obtain ⟨m,rfl⟩ := hd
        unfold f W
        simp only [ite_eq_left (dvd_mul_right p m),quotient_mul (prime_sign (hpr p h)).1]
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hF p h m) (by positivity)) (norm_nonneg _)).trans_eq ?_
        ring
      simp [f,hd]
    _ ≤ ∑ p ∈ P, primeWeight P p * ∑ m ∈ T, W m / ‖normN m‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p h => ?_
      rw [← Finset.mul_sum]
      have ht := divisor_shift (X := X) (by positivity) (half_pos hL) (hpr p h)
        (A.scaled _ p (hp h)) W (fun m => mul_nonneg (norm_nonneg _) (hG m))
      rw [show 2*(L/2)=L by ring,show 4*(L/2)=2*L by ring] at ht
      refine (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hm.le)).trans_eq ?_
      rw [primeWeight,mul_inv,← mul_assoc,one_div,
        show ‖normN p‖ = OrdinaryLaw.mass p by rw [normN,Complex.norm_natCast]; rfl]
    _ = _ := by rw [← Finset.sum_mul,primeWeight_sum hn hpr,one_mul]; rfl

theorem first_iter (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hF : ∀ m, 0 ≤ F m) (h : ∀ p ∈ P, ∀ m, F (p*m) = F m) (J : ℕ) :
    moment L X (fun x => ‖orderedMass P J x‖ * F x) ≤
      moment (2^J*L) (X/((2^i : ℕ) : ℝ)^J) F := by
  induction J generalizing L X with
  | zero => simp [orderedMass]
  | succ J ih =>
    refine (shift_majorant hL hp hn hF (fun p h' m => (h p h' m).le) J).trans ?_
    rw [pow_succ (2:ℝ),mul_assoc (2^J:ℝ),pow_succ' (((2^i : ℕ) : ℝ)),← div_div]
    exact ih (by positivity)

end Ordered
end SarnakK.PrimeTransfer
