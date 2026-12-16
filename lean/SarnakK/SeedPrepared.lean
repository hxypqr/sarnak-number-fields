module

public import SarnakK.SeedRange

/-!
# Quantitative prime supply at arbitrarily large seed scales

The constants for the small and the large pools depend only on the
fixed prime supply. The lower cutoff on n is allowed to depend on the
denominator from the already chosen cylinder.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset Filter NumberField Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

structure Prepared (a : 𝓞 K) (n : ℕ) (α γ : ℝ) where
  D : ProductData K
  denom : D.a = a
  order : D.m = 2^n
  valid : 2 ≤ D.m
  small_lo : α*n ≤ ∑ i ∈ D.S, invNorm i
  small_hi : (∑ i ∈ D.S, invNorm i) ≤ α*n+1
  atom : ∀ i ∈ D.S, invNorm i ≤ 2/(2:ℝ)^D.m
  large_hi : (∑ i ∈ D.L, invNorm i) ≤ γ+2
  large_lo : ∀ F ∈ D.S.powersetCard D.m, γ/(2*(D.m:ℝ)^5+1) ≤ ∑ i ∈ D.R F, invNorm i
  primes : ∀ i ∈ D.S ∪ D.L, Ideal.absNorm (Ideal.span {i}) ≤ normCap K D.m
  range : ∀ u ∈ D.pairs,
    (3:ℝ)/4 * normScale K D.m ≤ Ideal.absNorm (Ideal.span {D.raw u}) ∧
    Ideal.absNorm (Ideal.span {D.raw u}) ≤ normCap K D.m

set_option maxHeartbeats 1800000 in
theorem prepared_supply (A : BallSupply K) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧ ∀ a : 𝓞 K, a ≠ 0 →
      ∀ᶠ n : ℕ in atTop, Nonempty (Prepared a n α γ) := by
  obtain ⟨α,hα,hsmall⟩ := small_pool A
  obtain ⟨γ,hγ,hlarge⟩ := reservoirs A
  refine ⟨α,γ,hα,hγ,fun a ha => ?_⟩
  have ht : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hM : Tendsto (fun i : ℕ => ((2:ℕ)^i)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp ht
  filter_upwards [hsmall,hM.eventually hlarge,ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (2 * Ideal.absNorm (Ideal.span {a})))] with n hs hZ hm hb
  let m := (2:ℕ)^n
  obtain ⟨S,hS,hlo,hhi,hw⟩ := hs
  obtain ⟨Z⟩ := hZ
  refine ⟨Z.products hm ha hb hS,rfl,rfl,hm,hlo,hhi,hw,Z.upper,?_,
    Z.prime_cap hm ha hb hS,Z.norm_range hm ha hb hS⟩
  intro F hf
  have h := Z.lower _ (last_band hm ha hb hS hf).1
  rw [Nat.cast_pow] at h
  exact h

variable {a : 𝓞 K} {n : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem Prepared.family_range (η : ProductIndex K → (𝓞 K)ˣ) (x : 𝓞 K)
    (hx : x ∈ P.D.family η) :
    (3:ℝ)/4 * normScale K P.D.m ≤ Ideal.absNorm (Ideal.span {x}) ∧
    Ideal.absNorm (Ideal.span {x}) ≤ normCap K P.D.m := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [P.D.norm_value]
  exact P.range u hu

theorem Prepared.mass_lower :
    invNorm a * (γ/(2*(P.D.m:ℝ)^5+1)) * symMass P.D.S invNorm P.D.m ≤ P.D.mass := by
  have h := P.D.mass_lower P.large_lo
  rw [P.denom] at h
  exact h

theorem Prepared.atom_cost :
    (P.D.m:ℝ) * (2 / (2:ℝ)^P.D.m) ≤ 2 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [succ_le_pow_two P.D.m]

theorem Prepared.mass_pos (hg : 0 < γ) (h : 3 ≤ α*n) : 0 < P.D.mass := by
  have hm : 0 < P.D.m := lt_of_lt_of_le (by decide) P.valid
  have hp : 0 < (P.D.m:ℝ) := by positivity
  apply P.D.mass_pos (b := (P.D.m:ℝ)⁻¹) (by positivity) (by positivity)
    P.large_lo P.atom (by positivity)
  rw [mul_add,mul_inv_cancel₀ hp.ne']
  linarith only [P.atom_cost,h,P.small_lo]

end SarnakK.Seed
