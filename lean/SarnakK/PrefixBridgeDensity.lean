module

public import SarnakK.PrefixBridgeGeometry
public import SarnakK.PrefixBridgeChosen
public import SarnakK.RowBridgeVolume

/-!
# The final window at the seed radius

Choose the site density by shrinking the original seed radius in
each direction. The largest lower row then has no more sites than
the unshrunk nominal prefix volume, even with the padding needed
by both sets of row links.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter NumberField MeasureTheory Hecke Seed
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

def prefixDensity (e : Coordinates K) (C : ℝ) (m : ℕ) : ℝ :=
  prefixSites dK C (prefixOuter e) ((radius m : ℝ)^2)

theorem prefix_density_tail (e : Coordinates K) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ m : ℕ in atTop, 4 ≤ (radius m : ℝ)^2 ∧
      prefixSeedScale K m ≤ prefixDensity e C m ∧
      (normCap K m : ℝ) ≤ ((radius m : ℝ)^2)^dK := by
  have ht : Tendsto (fun m => (radius m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp radius_tendsto
  have hm : 0 < prefixMargin C (prefixOuter e) := by
    have := prefixOuter_pos e
    unfold prefixMargin
    positivity
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (prefixMargin C (prefixOuter e))),
    ht.eventually (eventually_ge_atTop ((base K : ℝ)^2))] with m h h₁ h₂
  have h₀ : 1 ≤ (radius m : ℝ) := (by norm_num : (1:ℝ) ≤ 2).trans h
  refine ⟨(show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h 2),?_,?_⟩
  · rw [prefixSeedScale,← radius_real_pow]
    refine (mul_le_of_le_one_left (by positivity) (by norm_num : (3:ℝ)/4 ≤ 1)).trans
      (pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hm).mpr ?_) _)
    rw [sq]
    exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
  · have he : normCap K m = normScale K m * (base K)^2 := pow_add _ _ _
    rw [he,Nat.cast_mul,Nat.cast_pow,← radius_real_pow,sq (radius m : ℝ),mul_pow]
    exact mul_le_mul_of_nonneg_left
      (h₂.trans (le_self_pow₀ h₀ (show dK ≠ 0 from Module.finrank_pos.ne'))) (by positivity)

theorem prefix_density_cover (e : Coordinates K) {C : ℝ} (hC : 1 ≤ C) (m : ℕ) :
    (6*(prefixPadding e : ℝ))^dK * prefixDensity e C m ≤ ((radius m : ℝ)^2)^dK := by
  have hd := prefixOuter_pos e
  have hm : 0 < prefixMargin C (prefixOuter e) := by unfold prefixMargin; positivity
  have h : 6*(prefixPadding e : ℝ) ≤ prefixMargin C (prefixOuter e) := by
    refine (mul_le_mul_of_nonneg_left (le_max_right 3 (prefixPadding e : ℝ))
      (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hd.le
  unfold prefixDensity prefixSites
  rw [← mul_pow,← mul_div_assoc, mul_comm (6 * _)]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hm).mpr
    (mul_le_mul_of_nonneg_left h (by positivity))) _

variable {S : EntropySlots K} {B : Type} [Fintype B] {r : B → Ideal (𝓞 K)}
    {F : PrefixFrame S.ideals r} {C : ℝ} {m J : ℕ}
    (Z : PrefixDesign e S F (radius m) (prefixDensity e C m))

theorem PrefixDesign.height (hC : 1 ≤ C)
    (h : ∀ j, ((radius m : ℝ)^2)^dK * S.spanSize j ≤ J) (j) :
    prefixDensity e C m * S.spanSize j ≤ J ∧ lowerSiteCount e (Z.q j) ≤ J := by
  obtain ⟨hl,hu⟩ := lowerSiteCount.bounds e (Z.large j) (Z.lower j).1 (Z.lower j).2
  rw [← mul_assoc] at hu
  have hb := hu.trans ((mul_le_mul_of_nonneg_right (prefix_density_cover e hC m)
    (S.spanSize_pos j).le).trans (h j))
  exact ⟨hl.trans hb,Nat.cast_le.mp hb⟩

end SarnakK.OrdinaryLaw
