module

public import SarnakK.RowSignBand

/-!
# The rational prime below a label exceeds half its archimedean scale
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

open Hecke
variable {e : Coordinates K} {P S : Finset (𝓞 K)} {Q C : ℝ}

theorem Band.restrict (b : Band e P Q C) (hs : S ⊆ P) : Band e S Q C :=
  ⟨b.positive,b.one,fun p hp => b.prime p (hs hp),fun p hp => b.expand p (hs hp),
    fun p hp => b.lower p (hs hp),b.embed,b.coord⟩

theorem primeBelow_large (B : BallSupply K) {Q : ℕ} {p : 𝓞 K} (hp : p ∈ B.T Q) :
    (Q:ℝ)/2 < rationalBelow p := by
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨hq,_,_⟩ := (B.full Q p).mp hp
  obtain ⟨hp',hl,_⟩ := B.bounds Q p hp
  obtain ⟨hr,hm⟩ := rationalBelow_spec hp'
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hdiv
  have hur : (Ideal.absNorm (Ideal.span {p}):ℝ) ≤ (rationalBelow p:ℝ)^d := by
    exact_mod_cast Nat.le_of_dvd (pow_pos hr.pos d) hdiv
  by_contra! hle
  have hc : (rationalBelow p:ℝ)^d ≤ (Q:ℝ)^d/2 := by
    refine (pow_le_pow_left₀ (by positivity) hle _).trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hd.ne')
  have ht : 0 < (Q:ℝ)^d := by positivity
  linarith only [ht,hc,hur,show 3/4*(Q:ℝ)^d ≤ (Ideal.absNorm (Ideal.span {p}):ℝ) from hl]

end SarnakK.SimLift
