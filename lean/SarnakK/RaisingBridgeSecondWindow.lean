module

public import SarnakK.RaisingBridgeSecondRoom
public import SarnakK.RaisingBridgeSmoothMark

/-!
# Counting second moments in a marked window

The first bound concerns the lower factor after the smooth prime
has been opened. The second concerns the combined mark before
opening. Neither bound uses a common period for the large labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Ordered Hecke

theorem ordered_second_count (e : Coordinates K) {L : ℝ} (hL : 1 < L) (B J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {a b i u H : ℕ},
      MarkedWindow a b B J i u H X → ∀ A : BallSupply K, ∀ P ⊆ A.T (2^i), P.Nonempty →
      let Y := X/((2^u : ℕ) : ℝ)
      (∑ m ∈ annulus K L Y, ‖orderedMass P J m‖^2) ≤
        C*(1+J/realMass P)^J*Y^dK := by
  obtain ⟨M,hM,h⟩ := second_room e hL B J
  have hl := zero_lt_one.trans hL
  refine ⟨M*L^dK,by positivity,?_⟩
  filter_upwards [h] with X hx
  intro a b i u H hw A P hp hn Y
  have hbase (r) (hr : r ≤ J) : harmonicMoment (annulus K (2^(J+r)*L)
      (Y/((2^i : ℕ) : ℝ)^(J+r))) (fun _ => 1) ≤ M := by
    have ht := hx.2.2 hw (J+r) (by omega) 1 (by decide)
    rw [pow_one,pow_one] at ht
    unfold Y
    rw [div_right_comm]
    refine le_trans ?_ ht
    have hx' := hx.1
    exact Finset.sum_le_sum_of_subset_of_nonneg (annulus_widen (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity))
      (fun _ _ _ => by positivity)
  have hy : 0 < Y := div_pos hx.1 (by positivity)
  refine (moment_count hl hy _ (fun _ => sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (second_plain hl hp hn hbase) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

variable {A : BallSupply K} {u : ℕ} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}

theorem smooth_le_ordered (hm : 0 < smoothMass A w u)
    (hs : realMass (A.T (2^u)) ≤ 2*smoothMass A w u) (m : 𝓞 K) :
    ‖smoothMark A w u m‖ ≤ 2 * ‖orderedMass (A.T (2^u)) 1 m‖ := by
  have hp := hm.trans_le (smoothMass_bounds A w u).2
  rw [norm_succ,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [Ideal.mem_span_singleton]
  split
  · rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (smoothWeight_bounds w u q).1 hm.le),orderedMass,
      norm_one,← mul_div_assoc,mul_one,div_le_div_iff₀ hm hp]
    exact (mul_le_of_le_one_left hp.le (smoothWeight_bounds w u q).2).trans hs
  simp

theorem smooth_level_sq {P : Finset (𝓞 K)} (J : ℕ) (hm : 0 < smoothMass A w u)
    (hs : realMass (A.T (2^u)) ≤ 2*smoothMass A w u) (m : 𝓞 K) :
    ‖level P (smoothMark A w u) J m‖^2 ≤
      4 * (‖orderedMass P J m‖^2 * ‖orderedMass (A.T (2^u)) 1 m‖^2) := by
  have ht : ‖(weight .liouville m : ℂ) * smoothMark A w u m‖ ≤
      2 * ‖orderedMass (A.T (2^u)) 1 m‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans
      (smooth_le_ordered hm hs m)
  rw [level,norm_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 1800000 in
theorem smooth_second_count (e : Coordinates K) {L : ℝ} (hL : 1 < L) (B J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {a b i u H : ℕ}, 1 < b →
      MarkedWindow a b B J i u H X → ∀ A : BallSupply K, ∀ P ⊆ A.T (2^i), P.Nonempty →
      ∀ w : ContDiffBump (1 : mixedEmbedding.mixedSpace K), 0 < smoothMass A w u →
      realMass (A.T (2^u)) ≤ 2*smoothMass A w u →
      (∑ m ∈ annulus K L X, ‖level P (smoothMark A w u) J m‖^2) ≤
        C*(1+J/realMass P)^J*(1+1/realMass (A.T (2^u)))*X^dK := by
  obtain ⟨M,hM,h⟩ := second_room e hL B J
  have hl := zero_lt_one.trans hL
  refine ⟨4*M*L^dK,by positivity,?_⟩
  filter_upwards [h] with X hx
  intro a b i u H hb hw A P hp hn w hm hs
  have hX := hx.1
  have hi := hw.separated hb hx.2.1
  let Q := A.T (2^u)
  let F m := ‖orderedMass Q 1 m‖^2
  have hQ : Q.Nonempty := by
    have ht : 0 < realMass Q := hm.trans_le (smoothMass_bounds A w u).2
    by_contra hh
    simp [Finset.not_nonempty_iff_eq_empty.mp hh,realMass] at ht
  have hw' (p) (h' : p ∈ P) (m) : F (p*m) = F m := by
    unfold F Q
    rw [orderedMass_dyadic_mul (A := A) (i := u) (Finset.Subset.refl _) hi.ne' (hp h')]
  have hbase (r) (hr : r ≤ J) :
      moment (2^(J+r)*L) (X/((2^i : ℕ) : ℝ)^(J+r)) F ≤
        (1+1/realMass Q)*M := by
    have ht := second_plain (A := A) (i := u) (P := Q) (L := 2^(J+r)*L)
      (X := X/((2^i : ℕ) : ℝ)^(J+r)) (J := 1) (M := M)
      (by positivity) (Finset.Subset.refl _) hQ
      (fun s hs => hx.2.2 hw (J+r) (by omega) (1+s) (by omega))
    simpa only [Nat.cast_one,pow_one] using ht
  have hh := second_iter hl hp hn (fun _ => sq_nonneg _) hw' hbase
  have ht := moment_mono L X (smooth_level_sq (P := P) J hm hs)
  rw [moment_mul] at ht
  refine (moment_count hl hX _ (fun _ => sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) (by positivity)).trans_eq ?_
  rw [mul_pow]
  unfold Q
  ring

end SarnakK.PrimeTransfer
