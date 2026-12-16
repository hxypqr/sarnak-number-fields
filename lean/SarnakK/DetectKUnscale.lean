module

public import SarnakK.DetectKProgression

/-! # Rational and smooth parts under an inverse affine substitution -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open Central Periodic OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)

open Lifting Lifting.Interpolation
variable {L j d B q : ℕ} {f : 𝓞 K → ℝ}


open PolynomialSpace

variable {p : ℕ} {a : 𝓞 K} {R : 𝓞 K → ℝ}

def retract (f : 𝓞 K → ℝ) (a : 𝓞 K) (p : ℕ) (t : 𝓞 K) :=
  f (t-a)/(p:ℝ)-f (0-a)/(p:ℝ)

theorem retract_span (h : (Terms.monomials e d).Spans f) (a : 𝓞 K) (p : ℕ) :
    (Terms.monomials e d).Spans (retract f a p) := by
  apply minus_spans _ (Terms.monomial_constant _ _ _)
  simpa only [sub_eq_add_neg,div_eq_inv_mul] using
    (DegreeDrop.translate h (-a)).scalar (p:ℝ)⁻¹

omit [NumberField K] in
theorem denom_negative {x : ℝ} (h : Denom q x) : Denom q (-x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨-n,by rw [mul_neg,hn,Int.cast_neg]⟩

theorem retract_rational (h : Rational q f) (a : 𝓞 K) (hp : 0 < p) :
    Rational (q*p) (retract f a p) := by
  have hv (m) : Cong m p (1/(p:ℝ)) (1/(p:ℝ)) :=
    Cong.same (a := 1) (by rw [mul_div_cancel₀ _ (by positivity),Int.cast_one])
  intro m x y he
  have h₁ := (h (x := x-a) (y := y-a) (m := m) (by rw [map_sub,map_sub,he])).mul (hv m)
  have h₂ := (h (x := 0-a) (y := 0-a) (m := m) rfl).mul (hv m)
  have hn := denom_negative (denom_of_cong h₂)
  simpa only [retract,sub_eq_add_neg,mul_one_div] using h₁.add (Cong.same hn.choose_spec)

theorem retract_regular {W : ℝ} (ha : ‖rawTime e a‖ ≤ L) (hp : 0 < p)
    (h : Regular e (2*L) W (f-R)) :
    Regular e L W ((fun t => f (t-a)/(p:ℝ))-retract R a p) := by
  intro x y hx hy
  have hb (z : 𝓞 K) (hz : ‖rawTime e z‖ ≤ 2*L) :
      ‖rawTime e (z-a)‖ ≤ 2*((2*L:ℕ):ℝ) := by
    rw [map_sub]
    refine (norm_sub_le _ _).trans ?_
    push_cast
    linarith
  have hh := h _ _ (hb x hx) (hb y hy)
  rw [map_sub,map_sub,sub_sub_sub_cancel_right] at hh
  refine le_trans ?_ hh
  have he :
      ((fun t => f (t-a)/(p:ℝ))-retract R a p) x -
        ((fun t => f (t-a)/(p:ℝ))-retract R a p) y = ((f-R) (x-a)-(f-R) (y-a))/(p:ℝ) := by
    simp only [Pi.sub_apply,retract]
    ring
  rw [he,abs_div,Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast (show L ≤ 2*L by omega))
    (div_le_self (abs_nonneg _) (by exact_mod_cast hp)) (by positivity) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
