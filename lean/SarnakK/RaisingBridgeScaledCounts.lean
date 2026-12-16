module

public import SarnakK.RaisingBridgeMeshDensity

/-!
# Scale-explicit row counts in a cube of side n h

At prime radius n, the single-row bound is uniform and the double
row has size at most a constant plus (4 n / h) to the field degree.
This is the factor multiplying the maximal prime weight in the
second-moment bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem cube_diameter_bound (e : Coordinates K) (N : ℕ)
    (x y : ↥(cube e N)) (j : Fin dK) :
    |(e (x.val - y.val) j : ℝ)| ≤ (N : ℝ) := by
  simpa only [neg_sub_neg] using neg_cube_diameter e y x j

theorem prime_volume_single (e : Coordinates K) {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    {p : 𝓞 K} (hp : p ∈ annulus K 2 n) :
    OrdinaryLaw.mass p ≤ 2 ^ dK * Fintype.card ↥(cube e (n*h)) := by
  rw [Fintype.card_coe,card_cube,Nat.cast_pow,← mul_pow]
  refine (annular_mass (by norm_num) (Nat.cast_pos.mpr hn) hp).2.trans ?_
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hh)) (by positivity)) _

theorem prime_volume_pair (e : Coordinates K) {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    {p q : 𝓞 K} (hp : p ∈ annulus K 2 n) (hq : q ∈ annulus K 2 n) :
    OrdinaryLaw.mass p * OrdinaryLaw.mass q ≤
      (4 * (n : ℝ) / h) ^ dK * Fintype.card ↥(cube e (n*h)) := by
  have h₁ := (annular_mass (by norm_num) (Nat.cast_pos.mpr hn) hp).2
  have h₂ := (annular_mass (by norm_num) (Nat.cast_pos.mpr hn) hq).2
  refine (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Fintype.card_coe,card_cube,Nat.cast_pow,Nat.cast_mul,← mul_pow,← mul_pow]
  congr 1
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem eventual_scaled_counts (e : Coordinates K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {h : ℕ}, 0 < h →
    ∀ (P : Finset (𝓞 K)) [∀ d, Fintype (PrimeAlphabet P d)],
    (∀ p ∈ P, Prime (Ideal.span {p})) →
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P →
    P ⊆ annulus K 2 n →
    BlockCounts (primeClasses P (fun v : ↥(cube e (n*h)) => v.val))
      ((4 * (n : ℝ) / h)^dK + c) (2^dK + c) := by
  obtain ⟨c,hc,hpack⟩ := eventual_ideal_block_counts e
  obtain ⟨t,ht⟩ := eventually_atTop.1 hpack
  refine ⟨c,hc,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t),
    eventually_gt_atTop (0 : ℕ)] with n hN hn
  intro h hh P _ hP hi hsub
  have hst := hN.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hh))
  exact ht ((n*h : ℕ) : ℝ) hst (fun v : ↥(cube e (n*h)) => v.val)
    Subtype.val_injective (cube_diameter_bound e _) (by rw [Fintype.card_coe,card_cube,Nat.cast_pow])
    (fun d : ↥P => Ideal.span {d.val}) (fun d => (hP d.val d.property).ne_zero)
    (distinct_prime_ideals hP hi) (A := (4 * (n : ℝ) / h)^dK) (C := 2^dK)
    (by positivity) (by positivity)
    (fun d => prime_volume_single e hn hh (hsub d.property))
    (fun d j _ => prime_volume_pair e hn hh (hsub d.property) (hsub j.property))

end SarnakK.PrimeTransfer
