module

public import SarnakK.RaisingBridgeCommonFamily
public import SarnakK.RaisingBridgeSecondWindow

/-!
# Uniform first absolute moment of the combined marked signal

Open the secondary divisor first, then use the ordered first moment
at the lower radius. The bound has no inverse prime mass loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

open Ordered

theorem marked_first_harmonic (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (hi : i ≠ u) (hm : 0 < smoothMass A (stripBump A u) u)
    (hs : realMass (A.T (2^u)) ≤ 2 * smoothMass A (stripBump A u) u) (J : ℕ) :
    moment (2*L) X (fun n => ‖markedSignal A P J u n‖) ≤
      2 * harmonicMoment (annulus K (4*(2^J*L)) (X/((2^u:ℕ):ℝ)/((2^i:ℕ):ℝ)^J))
        (fun _ => 1) := by
  let Q := A.T (2^u)
  have hQ : Q.Nonempty := by
    have ht : 0 < realMass Q := hm.trans_le (smoothMass_bounds A (stripBump A u) u).2
    by_contra hh
    simp [Finset.not_nonempty_iff_eq_empty.mp hh,realMass] at ht
  have hshift := mark_abs_shift (A := A) (P := Q) (X := X) (i := u) (W := orderedMass P J)
    hL (Finset.Subset.refl _) hQ (fun q hq => orderedMass_dyadic_mul hp hi hq J) 0
  have hzero (m : 𝓞 K) : orderedMass Q 0 m = 1 := rfl
  simp only [hzero,mul_one] at hshift
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hshift.trans (ordered_first_harmonic hL hp hn J)) (by norm_num : (0:ℝ) ≤ 2))
  rw [moment,Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hb : ‖(weight .liouville n : ℂ) * smoothMark A (stripBump A u) u n‖ ≤
      2 * ‖orderedMass Q 1 n‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans
      (smooth_le_ordered hm hs n)
  rw [markedSignal,level,norm_mul]
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq ?_
  rw [norm_mul]
  ring

theorem marked_first_count (A : BallSupply K) (hA : ThinBall A) (e : Coordinates K)
    (hL : 1 < L) (ha : 0 < a) (hb : 1 < b) (B J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      (∑ n ∈ annulus K (2*L) X, ‖markedSignal A P J u n‖) ≤ C*X^dK := by
  obtain ⟨M,hM,h⟩ := second_room e (show 1 < 2*L by linarith) B J
  obtain ⟨N,hN⟩ := eventually_atTop.mp hA.enough
  have hl := zero_lt_one.trans hL
  refine ⟨2*M*(2*L)^dK,by positivity,?_⟩
  filter_upwards [h,primary_eventually ha (eventually_ge_atTop N)] with X hx hidx
  intro i u H hw P hp hm
  have hi := hw.separated hb hx.2.1
  obtain ⟨hn,_⟩ := hw.primary_mass hx.2.1 hp hm
  obtain ⟨hm',hs,_⟩ := hN u ((hidx hw).trans hi.le)
  have hh := hx.2.2 hw J (by omega) 1 (by decide)
  rw [pow_one,pow_one,div_right_comm,show 2*(2^J*(2*L)) = 4*(2^J*L) by ring] at hh
  have hb' := (marked_first_harmonic (X := X) hl hp hn hi.ne hm' hs J).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  have hX := hx.1
  refine (moment_count (by positivity) hX _ (fun _ => norm_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_eq (by rw [mul_pow]; ring)

end SarnakK.PrimeTransfer
