module

public import SarnakK.KaiKResiduePhi
public import SarnakK.RowSignIdealPower
public import SarnakK.UnitFibres

/-!
# Uniform removal of proper prime powers on arbitrary subsets
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
variable {e : Coordinates K} {N l q M k Q : ℕ} {z t : 𝓞 K}

theorem root_gain (C : ℝ) (k d : ℕ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, C * Real.log (N:ℝ)^k ≤
      saving N (1/20) * Real.sqrt ((N:ℝ)^d) := by
  filter_upwards [saving_growing (by norm_num : (1/10:ℝ) < 1) (by norm_num : (0:ℝ) < 1/2) C,
    saving_once (by norm_num : (0:ℝ)<1/20) (by norm_num : (1/20:ℝ)<1/10) k,
    eventually_gt_atTop 0] with N h g hn
  have hn' : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hn
  have hL := Real.log_nonneg hn'
  rw [←Real.sqrt_eq_rpow] at h
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hL _)).trans ?_
  rw [mul_comm _ (Real.log _ ^ _),←mul_assoc]
  exact mul_le_mul (g.trans (by linarith [saving_pos N (1/20)]))
    (Real.sqrt_le_sqrt (le_self_pow₀ hn' hd.ne')) (by positivity) (saving_pos _ _).le

theorem power_room {C A : ℝ} (hc : 1 ≤ C) (ha : 1 ≤ A) (k d : ℕ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop,
      let X := C * (N:ℝ)^d
      ((⌊Real.log (N:ℝ)^k⌋₊:ℕ):ℝ) * (A * Real.sqrt X * (Real.log X / Real.log 2 + 1)) *
        Real.log X ≤ saving N (1/20) * (N:ℝ)^d := by
  filter_upwards [root_gain (A*Real.sqrt C) (k+5) d hd,
    logN_tendsto.eventually (eventually_ge_atTop (Real.log C)),
    logN_tendsto.eventually (eventually_ge_atTop ((d:ℝ)+4)),
    eventually_gt_atTop 0] with N h hu hv hn
  let L := Real.log (N:ℝ)
  let X := C*(N:ℝ)^d
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (Nat.one_le_cast.mpr hn))
  have hc' := zero_lt_one.trans_le hc
  have ha' := zero_lt_one.trans_le ha
  have hX := Real.log_nonneg hx
  have hL : 1 ≤ L := by change (d:ℝ)+4 ≤ L at hv; linarith
  have hv' : (d:ℝ)+4 ≤ L := hv
  have h₁ : Real.log X ≤ L^2 := by
    unfold X
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    change Real.log C + d*L ≤ L^2
    change Real.log C ≤ L at hu
    nlinarith
  have h₂ : Real.log X / Real.log 2 + 1 ≤ L^3 := by
    have he : Real.log X / Real.log 2 ≤ 2*L^2 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    nlinarith [show 4 ≤ L by linarith,show 1 ≤ L^2 from one_le_pow₀ hL]
  have h₃ := Real.log_pos (by norm_num : (1:ℝ)<2)
  change (⌊L^k⌋₊:ℝ) * (A * Real.sqrt X * (Real.log X / Real.log 2 + 1)) * Real.log X ≤ _
  calc
    _ ≤ L^k * (A * Real.sqrt X * L^3) * L^2 := by
      gcongr
      exact Nat.floor_le (pow_nonneg (zero_le_one.trans hL) _)
    _ = (A*Real.sqrt C*L^(k+5)) * Real.sqrt ((N:ℝ)^d) := by
      unfold X
      rw [Real.sqrt_mul hc'.le,pow_add]
      ring
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg ((N:ℝ)^d))
      rwa [mul_assoc (saving N _),Real.mul_self_sqrt (by positivity)] at h'

def primeSum (A : Finset R) :=
  ∑ x ∈ A with Prime (Ideal.span {x}), Real.log ((Ideal.span {x}).absNorm:ℝ)

theorem proper_uniform (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ centredBox e N,
      |(∑ x ∈ S, principalMangoldt x) - primeSum S| ≤ saving N (1/20) * boxSize e N := by
  obtain ⟨k,hk⟩ := few_generators e
  obtain ⟨A,ha,hA⟩ := prefix_ideal_count K
  obtain ⟨C,_,hC⟩ := coordinate_norm_cap e
  filter_upwards [hk,power_room (le_max_left 1 C) ha k dK Module.finrank_pos,
    logN_tendsto.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N hg h hL hn S hs
  have hx := one_le_mul_of_one_le_of_one_le (le_max_left 1 C)
    (one_le_pow₀ (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ N) (n := dK))
  refine (proper_power_cost hA hx S ?_ ⌊Real.log (N:ℝ)^k⌋₊ ?_).trans
    (h.trans (mul_le_mul_of_nonneg_left (boxSize_lower e N) (saving_pos _ _).le))
  · intro x hx
    refine (hC N (by positivity) x ?_).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity))
    intro i
    exact (norm_le_pi_norm (rawTime e x) i).trans
      ((raw_centred e (by positivity) _).mp (hs hx))
  · intro x _
    by_cases h₀ : x = 0
    · subst x
      refine le_trans (b := 1) (Finset.card_le_one.mpr ?_) (Nat.le_floor ?_)
      · intro y hy z hz
        have hy₀ := Ideal.span_singleton_eq_bot.mp
          ((Finset.mem_filter.mp hy).2.trans (Ideal.span_singleton_eq_bot.mpr rfl))
        have hz₀ := Ideal.span_singleton_eq_bot.mp
          ((Finset.mem_filter.mp hz).2.trans (Ideal.span_singleton_eq_bot.mpr rfl))
        exact hy₀.trans hz₀.symm
      rw [Nat.cast_one]
      exact one_le_pow₀ hL
    refine (Finset.card_le_card ?_).trans (Nat.le_floor (hg (Ideal.span {x})))
    intro y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hs hy,fun h₀' => h₀ (Ideal.span_singleton_eq_bot.mp
      (he.symm.trans (Ideal.span_singleton_eq_bot.mpr h₀'))),he⟩

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
