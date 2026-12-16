module

public import SarnakK.RowSignLocation
public import SarnakK.RowBridgeInverse
public import SarnakK.MarkWaveRepresentatives
public import SarnakK.RaisingBridgeBoxRoom
public import SarnakK.RaisingBridgeMetric

/-!
# A common coordinate bound for prime dilation and separated centres
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open PrimeTransfer Hecke Frequency

structure Band (e : Coordinates K) (P : Finset (𝓞 K)) (Q C : ℝ) : Prop where
  positive : 0 < Q
  one : 1 ≤ C
  prime : ∀ p ∈ P, Prime (Ideal.span {p})
  expand : ∀ p ∈ P, ‖timeMul e p‖ ≤ C * Q
  lower : ∀ p ∈ P, ∀ t : V, Q * ‖t‖ ≤ C * ‖timeMul e p t‖
  embed : ∀ x : 𝓞 K, ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ C * ‖rawTime e x‖
  coord : ∀ R : ℝ, 0 ≤ R → ∀ x : 𝓞 K,
    (∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ R) → ‖rawTime e x‖ ≤ C * R

theorem all_bands (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : BallSupply K) (Q : ℕ), 0 < Q → Band e (B.T Q) Q C := by
  obtain ⟨A,hA,ha⟩ := centred_embedding_cap e
  obtain ⟨D,hD,hd⟩ := coordinates_cap e
  obtain ⟨L,hL⟩ := timeMul_extension e
  obtain ⟨F,hF,hf⟩ := MarkWave.multiplier_bound e
  let C := 1 + A + D + 2*‖L‖ + F
  have hc : 1 ≤ C := by unfold C; linarith [norm_nonneg L]
  refine ⟨C,hc,?_⟩
  intro B Q hQ
  refine ⟨by positivity,hc,fun p hp => (B.bounds Q p hp).1,?_,?_,?_,?_⟩
  · intro p hp
    exact (hf B Q p hp).trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [norm_nonneg L]) (by positivity))
  · intro p hp t
    have hp' : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (B.bounds Q p hp).1.ne_zero
    exact (dyadic_inverse_bound L hL hQ hp' (B.scaled Q p hp) t).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (norm_nonneg _))
  · intro x φ
    have hm := (raw_centred e (norm_nonneg (rawTime e x)) x).mpr le_rfl
    exact (ha _ (norm_nonneg _) x hm φ).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [norm_nonneg L]) (norm_nonneg _))
  intro R hR x hx
  exact ((raw_centred e (mul_nonneg hD.le hR) x).mp (hd hR x hx)).trans
    (mul_le_mul_of_nonneg_right (by unfold C; linarith [norm_nonneg L]) hR)

variable {e : Coordinates K} {I P : Finset (𝓞 K)} {Q C : ℝ}

theorem Band.ne (b : Band e P Q C) {p : 𝓞 K} (hp : p ∈ P) : p ≠ 0 :=
  mt Ideal.span_singleton_eq_bot.mpr (b.prime _ hp).ne_zero

theorem Band.separate (b : Band e P Q C) {h : ℕ} (hs : SeparatedCentres I h)
    (x y : ↥I) (hxy : x ≠ y) :
    (h:ℝ) ≤ C * ‖rawTime e x.val - rawTime e y.val‖ := by
  obtain ⟨φ,hφ⟩ := hs _ x.property _ y.property (mt Subtype.ext hxy)
  have h := b.embed (x.val-y.val) φ
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub,map_sub] at h
  exact hφ.trans h

theorem Band.near (b : Band e P Q C) (x y p q : 𝓞 K) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ φ : K →+* ℂ, ‖φ ((p*x : 𝓞 K) : K) - φ ((q*y : 𝓞 K) : K)‖ ≤ B) :
    ‖timeMul e p (rawTime e x) - timeMul e q (rawTime e y)‖ ≤ C*B := by
  rw [timeMul_raw,timeMul_raw,← map_sub]
  apply b.coord B hB
  intro φ
  rw [RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub]
  exact h φ

end SarnakK.SimLift
