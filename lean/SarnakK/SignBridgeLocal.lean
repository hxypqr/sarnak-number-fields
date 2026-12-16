module

public import SarnakK.SignBridgeChange
public import SarnakK.RaisingBridgeCost
public import Mathlib.Analysis.Complex.Basic

/-!
# Testing longer words through their local restrictions

The real dictionary permits a different constant phase on each
short cube. Values outside the short cube are irrelevant. The
pointwise maximum is taken before summing over the centres.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open PrimeTransfer
open scoped BigOperators Classical

variable {G : Type}

def realWaves (C : Finset G) (S : Set (G → ℂ)) : Set (G → ℝ) :=
  {A | ∃ w ∈ S, (∀ i, ‖w i‖ ≤ 1) ∧ ∃ a : ℂ, ‖a‖ ≤ 1 ∧ ∀ i ∈ C, A i = (a * w i).re}

theorem realWave_estimate {C : Finset G} {S : Set (G → ℂ)} {A : G → ℝ} {c : ℝ}
    (hA : WaveCost (realWaves C S) c A) (f : G → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hw : ∀ w ∈ S, (∀ i, ‖w i‖ ≤ 1) →
      ‖∑ i ∈ C, (f i : ℂ) * w i‖ / C.card ≤ v) :
    |𝔼 i ∈ C, f i * A i| ≤ c * v := by
  refine hA.testing (fun F => 𝔼 i ∈ C, f i * F i) hv ?_ ?_ ?_ ?_
  · simp
  · intro r X
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_expect]
    exact Finset.expect_congr rfl fun i _ => mul_left_comm _ _ _
  · intro s t X Y _ _
    simp only [Pi.sub_apply,mul_sub,Finset.expect_sub_distrib]
  · rintro F ⟨w,hw₁,hw₂,a,ha,hF⟩
    have he : (∑ i ∈ C, f i * F i) = (a * ∑ i ∈ C, (f i : ℂ) * w i).re := by
      rw [Finset.mul_sum,Complex.re_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hF i hi,mul_left_comm a]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [Finset.expect_eq_sum_div_card,he,abs_div,show |(C.card : ℝ)| = C.card from abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hw w hw₁ hw₂)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha

theorem sign_local_bound [AddCommGroup G] (U D C : Finset G) (hC : C.Nonempty)
    (S : Set (G → ℂ)) (v f A : G → ℝ) {c : ℝ}
    (hU : ∀ x ∉ U, A x = 0) (hD : ∀ x, A x ≠ 0 → ∀ i ∈ C, x - i ∈ D)
    (hA : ∀ y ∈ D, WaveCost (realWaves C S) c (fun i => A (y+i)))
    (hv : ∀ y ∈ D, 0 ≤ v y)
    (hw : ∀ y ∈ D, ∀ w ∈ S, (∀ i, ‖w i‖ ≤ 1) →
      ‖∑ i ∈ C, (f (y+i) : ℂ) * w i‖ / C.card ≤ v y) :
    |∑ x ∈ U, f x * A x| ≤ c * (∑ y ∈ D, v y) := by
  have hu : ∀ x ∉ U, f x * A x = 0 := fun x hx => by rw [hU _ hx,mul_zero]
  rw [sign_sum_shift U D C hC (fun x => f x * A x) hu
    (fun x hx => hD x (right_ne_zero_of_mul hx)),Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  exact realWave_estimate (hA y hy) (fun i => f (y+i)) (hv y hy) (hw y hy)

/-- One common window and one common short side suffice for all
pullbacks. The local descriptions can depend on both the prime and
the centre. -/
theorem sign_dilated_bound [CommRing G] [IsDomain G]
    (T U D D' C : Finset G) [Nonempty ↥T] (hC : C.Nonempty)
    (S : Set (G → ℂ)) (w v f A : G → ℝ) {M c : ℝ}
    (hT : ∀ p ∈ T, p ≠ 0 ∧ ∀ x, f (p*x) = -f x)
    (hU : ∀ n ∉ U, A n = 0) (hD : ∀ p ∈ T, ∀ x, A (p*x) ≠ 0 → x ∈ D)
    (hsub : ∀ x ∈ D, ∀ i ∈ C, x - i ∈ D')
    (hw : ∀ p ∈ T, |w p| ≤ M)
    (hA : ∀ p ∈ T, ∀ y ∈ D', WaveCost (realWaves C S) c (fun i => A (p*(y+i))))
    (hv : ∀ y ∈ D', 0 ≤ v y)
    (hm : ∀ y ∈ D', ∀ φ ∈ S, (∀ i, ‖φ i‖ ≤ 1) →
      ‖∑ i ∈ C, (f (y+i) : ℂ) * φ i‖ / C.card ≤ v y) :
    |∑ n ∈ U, (𝔼 p : ↥T, w p.val * if p.val ∣ n then 1 else 0) * (f n * A n)| ≤
      M * (c * (∑ y ∈ D', v y)) := by
  refine sign_pull_bound T U D w f A hT hU hD hw (fun p hp => ?_)
  exact sign_local_bound D D' C hC S v f (fun x => A (p*x))
    (fun x hx => Classical.byContradiction fun ha => hx (hD p hp x ha))
    (fun x hx => hsub x (hD p hp x hx)) (hA p hp) hv hm

end SarnakK.OrdinaryLaw
