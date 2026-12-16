module

public import SarnakK.RaisingBridgeMarkMoment
public import SarnakK.RaisingBridgeSmoothMark
public import SarnakK.HeckeBridgeSize
public import SarnakK.HeckeBridgeVariation

/-!
# The normalization after the large divisor substitution

The remaining ordered density has a first moment independent of
the size of the primary window. A bump losing at most half of the
large mass still supplies a fixed fraction of the large labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

variable {A : BallSupply K} {P : Finset (𝓞 K)} {i u : ℕ} {L Y M : ℝ}
    {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}

theorem ordered_first_harmonic (hL : 0 < L) (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty)
    (J : ℕ) :
    ∑ m ∈ annulus K (4*L) Y, ‖orderedMass P J m‖ / ‖normN m‖ ≤
      harmonicMoment (annulus K (4*(2^J*L)) (Y/((2^i : ℕ) : ℝ)^J)) (fun _ => 1) := by
  induction J generalizing L Y with
  | zero => simp [harmonicMoment,orderedMass]
  | succ J ih =>
    have h := mark_abs_shift (A := A) (X := Y) (L := 2*L) (by positivity) hp hn
      (W := fun _ => 1) (fun _ _ _ => rfl) J
    simp only [one_mul,← mul_assoc (2:ℝ) 2 L,show (2:ℝ)*2=4 by norm_num] at h
    rw [pow_succ (2:ℝ),mul_assoc (2^J:ℝ),pow_succ' (((2^i : ℕ) : ℝ)),← div_div]
    exact h.trans (ih (by positivity))

theorem ordered_first_count (hL : 0 < L) (hY : 0 < Y)
    (hp : P ⊆ A.T (2^i)) (hn : P.Nonempty) (J : ℕ)
    (hbot : harmonicMoment (annulus K (4*(2^J*L)) (Y/((2^i : ℕ) : ℝ)^J)) (fun _ => 1) ≤ M) :
    ∑ m ∈ annulus K (4*L) Y, ‖orderedMass P J m‖ ≤ M*(4*L)^dK * Y^dK := by
  rw [mul_assoc,← mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((ordered_first_harmonic hL hp hn J).trans hbot) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have hx : 0 < ‖normN m‖ ∧ ‖normN m‖ ≤ (4*L*Y)^dK := by
    rw [normN,Complex.norm_natCast]
    obtain ⟨hl,hu⟩ := annular_mass (by positivity) hY hm
    exact ⟨lt_of_lt_of_le (by positivity) hl,hu⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hx.1]
  exact mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)

theorem smooth_count (h : realMass (A.T (2^u)) ≤ 2*smoothMass A w u) :
    ((A.T (2^u)).card : ℝ) ≤ 3 * smoothMass A w u * ((2^u : ℕ) : ℝ)^dK := by
  let R := A.T (2^u)
  let Q := ((2^u : ℕ) : ℝ)
  calc
    _ = ∑ _q ∈ R, (1:ℝ) := by simp [R]
    _ ≤ ∑ q ∈ R, 1/‖normN q‖ * (5/4 * Q^dK) := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hl,hu⟩ := (A.bounds _ q hq).2
      rw [normN,Complex.norm_natCast,div_mul_eq_mul_div,one_mul]
      exact (one_le_div (lt_of_lt_of_le (by positivity) hl)).mpr hu
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have hu : 0 ≤ smoothMass A w u := (smoothMass_bounds A w u).1
      change realMass R * (5/4 * Q^dK) ≤ 3 * smoothMass A w u * Q^dK
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold R; linarith only [h,hu]) (by positivity)

theorem whole_count (A : BallSupply K) :
    ∀ᶠ u : ℕ in atTop, (u:ℝ)+1 ≤ (A.T (2^u)).card := by
  obtain ⟨c,hc,ht⟩ := A.dyadic_lower
  filter_upwards [ht,A.cell_card_growth hc 1 1] with u hu h
  have hcell : A.Cell u A.r c (A.T (2^u)) :=
    ⟨Finset.Subset.refl _,hu.1,hu.2,1,Metric.mem_ball_self A.pos,
      fun p hp => Metric.mem_ball.mp ((A.full _ p).mp hp).2.2⟩
  simpa only [one_mul,pow_one] using h _ _ hcell

end SarnakK.PrimeTransfer
