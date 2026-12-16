module

public import SarnakK.HeckeBridgeFrame
public import SarnakK.RaisingBridgeTileSum
public import SarnakK.RaisingBridgeMarkRoom

/-!
# The primary period fits after the larger prime has been opened

The complete period is raised to a fixed power for repeated hits.
The extra power in the grid radius leaves a square root to absorb
the secondary dilation and the side of a short tile.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke Ordered

variable {P : Finset (𝓞 K)} {A : BallSupply K} {a b B J i u H : ℕ} {X : ℝ}

theorem primary_prime (hp : P ⊆ A.T (2^i)) :
    ∀ p ∈ P, Prime (Ideal.span {p}) :=
  fun p h => (A.bounds _ p (hp h)).1

theorem primary_coprime (hp : P ⊆ A.T (2^i)) : Coprime P :=
  principal_primes_coprime P (primary_prime hp) fun _ h _ h' => A.inj _ (hp h) (hp h')

theorem primary_square (A : BallSupply K) (J : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ P ⊆ A.T (2^i),
      (Ideal.absNorm (period P J) : ℝ)^2 ≤ gridRadius K i := by
  obtain ⟨c,hc,ht⟩ := A.count
  have h : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ht' : Tendsto (fun i : ℕ => ((2^i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h
  filter_upwards [h.eventually ((tendsto_order.mp ht).2 (c+1) (by linarith)),
    ht'.eventually (eventually_ge_atTop (2*J*(c+1)))] with i hsum hi
  intro P hp
  have hpos (p) (h' : p ∈ A.T (2^i)) : 0 < OrdinaryLaw.mass p :=
    OrdinaryLaw.mass_pos (prime_sign (A.bounds _ p h').1).1
  have hlog : ∑ p ∈ P, Real.log (OrdinaryLaw.mass p) ≤ (c+1)*((2^i : ℕ) : ℝ)^dK := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hp ?_).trans
      ((div_lt_iff₀ (by positivity : 0 < ((2^i : ℕ) : ℝ)^dK)).mp hsum).le
    intro p h' _
    apply Real.log_nonneg
    unfold OrdinaryLaw.mass
    exact_mod_cast (show 1 ≤ Ideal.absNorm (Ideal.span {p}) from Nat.one_le_iff_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp (A.bounds _ p h').1.ne_zero))
  have hprod : 0 < ∏ p ∈ P, OrdinaryLaw.mass p :=
    Finset.prod_pos fun p h' => hpos p (hp h')
  rw [period_eq (primary_coprime hp),map_pow,map_prod,Nat.cast_pow,Nat.cast_prod]
  change ((∏ p : ↥P, OrdinaryLaw.mass p.val)^J)^2 ≤ _
  rw [Finset.prod_coe_sort,gridRadius,← Real.log_le_iff_le_exp (by positivity),
    Real.log_pow,Real.log_pow,Real.log_prod (fun p h' => (hpos p (hp h')).ne'),
    Nat.cast_ofNat,← mul_assoc,pow_succ']
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hi (by positivity))

theorem MarkedWindow.tile_volume (hw : MarkedWindow a b B J i u H X) (hx : 1 < Real.log X) :
    (((2^u : ℕ):ℝ) * ((2^i : ℕ):ℝ)) ≤ (Real.log X)^(B+1) := by
  have hp : (2^i : ℝ) ≤ Real.log X :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 2 ≠ 0)).trans hw.small_upper
  rw [pow_succ]
  push_cast
  exact mul_le_mul hw.large_upper hp (by positivity) (pow_nonneg (zero_lt_one.trans hx).le _)

theorem MarkedWindow.tile_side (hw : MarkedWindow a b B J i u H X) (hb : 1 < b)
    (hx : 1 < Real.log X) : 2^u*2^i ≤ H := by
  have hi := hw.separated hb hx
  have hle : (2:ℝ)^u*2^i ≤ H := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : 1 ≤ (2:ℝ)) hi.le) (by positivity)).trans ?_
    rw [← sq]
    exact (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))
      (by decide : 2 ≤ 20)).trans hw.side_lower
  exact_mod_cast hle

theorem primary_room (B J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X →
      gridRadius K i ≤ X → ∀ M : ℝ, M^2 ≤ gridRadius K i →
        M ≤ X/((2^u : ℕ):ℝ)/((2^i : ℕ):ℝ) := by
  filter_upwards [log_room 1 ((B+1)*2),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X h ht
  intro a b i u H hw hg M hm'
  let R := ((2^u : ℕ):ℝ)*((2^i : ℕ):ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hR : R^2 ≤ X := by
    rw [← one_le_div (by positivity : 0 < R^2)]
    exact h _ (by positivity) (by rw [pow_mul]; exact pow_le_pow_left₀ hr.le (hw.tile_volume ht) _)
  rw [div_div,le_div_iff₀ hr]
  change M*R ≤ X
  nlinarith only [sq_nonneg (M-R),hm'.trans hg,hR]

end SarnakK.PrimeTransfer
