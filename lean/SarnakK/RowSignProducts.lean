module

public import SarnakK.RowSignGrid
public import SarnakK.SignBridgeHorizontalPair
public import SarnakK.ForbiddenColours

/-!
# Two products of distinct rational colours detect a horizontal relation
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

open Horizontal Overlap

variable {p q a b : 𝓞 K}

theorem product_colour_data (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q})) :
    p*q ≠ 0 ∧ 0 < rationalBelow p * rationalBelow q ∧
      p*q ∣ ((rationalBelow p * rationalBelow q : ℕ) : 𝓞 K) := by
  have hp' : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hp.ne_zero
  have hq' : q ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hq.ne_zero
  obtain ⟨hu,hp⟩ := rationalBelow_spec hp
  obtain ⟨hv,hq⟩ := rationalBelow_spec hq
  rw [Nat.cast_mul]
  exact ⟨mul_ne_zero hp' hq',Nat.mul_pos hu.pos hv.pos,
    mul_dvd_mul (Ideal.mem_span_singleton.mp hp) (Ideal.mem_span_singleton.mp hq)⟩

theorem product_colours_coprime (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (ha : Prime (Ideal.span {a})) (hb : Prime (Ideal.span {b}))
    (hc : Disjoint ({rationalBelow p,rationalBelow q} : Finset ℕ)
      {rationalBelow a,rationalBelow b}) :
    Nat.Coprime (rationalBelow p * rationalBelow q) (rationalBelow a * rationalBelow b) := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  have h (i j : ℕ) (hi : Nat.Prime i) (hj : Nat.Prime j)
      (hi' : i ∈ ({rationalBelow p,rationalBelow q} : Finset ℕ))
      (hj' : j ∈ ({rationalBelow a,rationalBelow b} : Finset ℕ)) :
      Nat.Coprime i j :=
    (Nat.coprime_primes hi hj).mpr (fun he => Finset.disjoint_left.mp hc hi' (he.symm ▸ hj'))
  exact ⟨⟨h _ _ (rationalBelow_spec hp).1 (rationalBelow_spec ha).1 (by simp) (by simp),
    h _ _ (rationalBelow_spec hp).1 (rationalBelow_spec hb).1 (by simp) (by simp)⟩,
    h _ _ (rationalBelow_spec hq).1 (rationalBelow_spec ha).1 (by simp) (by simp),
    h _ _ (rationalBelow_spec hq).1 (rationalBelow_spec hb).1 (by simp) (by simp)⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem relation_of_products (e : Coordinates K)
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (ha : Prime (Ideal.span {a})) (hb : Prime (Ideal.span {b}))
    (hc : Disjoint ({rationalBelow p,rationalBelow q} : Finset ℕ)
      {rationalBelow a,rationalBelow b})
    {f : V → ℝ} {d : ℕ} {B H : ℝ} {z : V}
    (hfit : ‖timeMul e (p*q*(a*b))‖ * gridWidth d (2*B) ≤ H)
    (h₁ : Marked e d f (Metric.closedBall z H) 1 B (p*q))
    (h₂ : Marked e d f (Metric.closedBall z H) 1 B (a*b)) :
    Relation d f (Metric.closedBall z H) 1 B := by
  obtain ⟨hp',hu,hpq⟩ := product_colour_data hp hq
  obtain ⟨ha',_,hab⟩ := product_colour_data ha hb
  obtain ⟨P,dP,hP⟩ := h₁
  obtain ⟨Q,dQ,hQ⟩ := h₂
  have hd := (totalDegree_sub (pull e (a*b) P) (pull e (p*q) Q)).trans
    (max_le ((pull_degree _ _ _).trans dP) ((pull_degree _ _ _).trans dQ))
  obtain ⟨c,hc'⟩ := window_constant e (mul_ne_zero hp' ha') hd z hfit (by
    intro x hx
    have hw : timeMul e (p*q*(a*b)) x ∈ Metric.closedBall z H := by
      rwa [Metric.mem_closedBall,dist_eq_norm]
    have hP' := hP (timeMul e (a*b) x) (by rwa [Set.mem_preimage,← timeMul_mul])
    have hQ' := hQ (timeMul e (p*q) x)
      (by rwa [Set.mem_preimage,← timeMul_mul,mul_comm (a*b) (p*q)])
    rw [Function.comp_apply,← timeMul_mul] at hP'
    rw [Function.comp_apply,← timeMul_mul,mul_comm (a*b) (p*q)] at hQ'
    rw [intEval,map_sub,pull_eval,pull_eval]
    rw [abs_le] at hP' hQ' ⊢
    constructor <;> linarith only [hP',hQ'])
  obtain ⟨R,dR,hR⟩ := pull_descent e hc' hu (product_colours_coprime hp hq ha hb hc) hpq hab
  refine ⟨R,dR.trans dP,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := (timeMulEquiv e hp').surjective x
  rw [timeMulEquiv_apply] at ht
  rw [← ht,← pull_eval,hR]
  exact hP t (show timeMul e (p*q) t ∈ Metric.closedBall z H by rwa [ht])

end SarnakK.SimLift
