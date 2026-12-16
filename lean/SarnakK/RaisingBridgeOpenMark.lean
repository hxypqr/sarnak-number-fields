module

public import SarnakK.RaisingBridgeMarkPrime

/-!
# Opening the large prime before taking a second moment

The smaller dyadic family survives as a nonnegative density on the
lower annulus. Only a single divisor substitution is used for each
large prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Frequency

variable {A : BallSupply K} {P : Finset (𝓞 K)} {i u : ℕ} {L X : ℝ}
    {F : 𝓞 K → ℂ} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}

omit [NumberField K] in
theorem sum_prime_multiples {q : 𝓞 K} (hq : q ≠ 0) {S T : Finset (𝓞 K)}
    (hs : ∀ n ∉ S, F n = 0) (ht : ∀ m, q*m ∈ S → m ∈ T) :
    ∑ n ∈ S, (if q ∣ n then F n else 0) = ∑ m ∈ T, F (q*m) := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ n ∈ T.image (q*·), F n := by
      refine Finset.sum_subset ?_ ?_
      · intro n hn
        obtain ⟨h,m,rfl⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_image.mpr ⟨m,ht m h,rfl⟩
      · intro n hn h
        obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hn
        exact hs _ fun hh => h (Finset.mem_filter.mpr ⟨hh,dvd_mul_right _ _⟩)
    _ = _ := Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq h)

theorem weightedMark_open (hp : P ⊆ A.T (2^i)) (hi : i ≠ u)
    (j : ℕ) (a : 𝓞 K → ℝ) {S T : Finset (𝓞 K)}
    (hs : ∀ n ∉ S, F n = 0) (ht : ∀ q ∈ A.T (2^u), ∀ m, q*m ∈ S → m ∈ T) :
    ∑ n ∈ S, level P (weightedMark (A.T (2^u)) a) j n * F n =
      ∑ m ∈ T, (‖orderedMass P j m‖ : ℂ) * (-(weight .liouville m : ℂ)) *
        ∑ q ∈ A.T (2^u), (a q : ℂ) * F (q*m) := by
  let g (q n : 𝓞 K) := (weight .liouville n : ℂ) * (a q : ℂ) * orderedMass P j n * F n
  calc
    _ = ∑ q ∈ A.T (2^u), ∑ n ∈ S, (if q ∣ n then g q n else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [level,weightedMark,Ideal.mem_span_singleton,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split <;> simp [g]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := T)]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hz,hw⟩ := prime_sign (A.bounds _ q hq).1
      rw [sum_prime_multiples hz (F := g q) (fun n h => by simp [g,hs n h]) (ht q hq)]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g,liouville_mul,hw,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,
        orderedMass_dyadic_mul hp hi hq,orderedMass_norm_cast]
      ring

theorem smoothMark_open (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hi : i ≠ u)
    (j : ℕ) (hm : 0 < smoothMass A w u)
    (hs : ∀ n ∉ annulus K (2*L) X, F n = 0) :
    (smoothMass A w u : ℂ) *
      (∑ n ∈ annulus K (2*L) X, level P (smoothMark A w u) j n * F n) =
      ∑ m ∈ annulus K (4*L) (X/((2^u : ℕ) : ℝ)), (‖orderedMass P j m‖ : ℂ) *
        (-(weight .liouville m : ℂ)) *
          ∑ q ∈ A.T (2^u), (smoothWeight w u q : ℂ) * F (q*m) := by
  have ht (q) (hq : q ∈ A.T (2^u)) (m) (hx : q*m ∈ annulus K (2*L) X) :
      m ∈ annulus K (4*L) (X/((2^u : ℕ) : ℝ)) :=
    dyadic_mem_annulus_of_mul (by positivity) hL (A.scaled _ q hq) hx
  have hn : (smoothMass A w u : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold smoothMark
  rw [weightedMark_open hp hi j _ hs ht,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ hn]

end SarnakK.PrimeTransfer
