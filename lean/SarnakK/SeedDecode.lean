module

public import SarnakK.SeedPayload
public import SarnakK.SeedPlan

/-!
# The bounded decoder as a function of a finite message

Off the integral divisor list the decoder returns zero. Its output on
the list agrees with the shifted cylinder on the original timed law.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.OrdinaryLaw
open MeasureTheory Sampling
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
    {q : Ideal (𝓞 K)} {P : Finset (𝓞 K)} {n : ℕ} {J : Finset K}
local notation "Y" => TimedOrbit K

def decodeIntegral (e : Coordinates K) (hp : ∀ d : ↥P, d.val ≠ 0)
    (g : SeedCode K n × (↥J → ℝ) → ℝ) (c : SeedPayload q hp n)
    (i x : 𝓞 K) (b : ↥J → Bool) : ℝ :=
  if h : x ∈ P then entryRead e (hp ⟨_,h⟩) (c.2 ⟨_,h⟩) g i b else 0

def decodePayload (e : Coordinates K) (hp : ∀ d : ↥P, d.val ≠ 0)
    (g : SeedCode K n × (↥J → ℝ) → ℝ) (c : SeedPayload q hp n)
    (i x : K) (b : ↥J → Bool) : ℝ :=
  decodeIntegral e hp g c (integralIndex i) (integralIndex x) b

theorem decodePayload_bound (e : Coordinates K) (hp : ∀ d : ↥P, d.val ≠ 0)
    {g : SeedCode K n × (↥J → ℝ) → ℝ} (hg : ∀ z, |g z| ≤ 1) (c : SeedPayload q hp n)
    (i x : K) (b : ↥J → Bool) : |decodePayload e hp g c i x b| ≤ 1 := by
  unfold decodePayload decodeIntegral
  split
  · exact entryRead_bound _ _ _ hg _ _
  · norm_num

theorem decodePayload_eq (e : Coordinates K) (hq : q ≠ ⊥) (hp : ∀ d : ↥P, d.val ≠ 0)
    (g : SeedCode K n × (↥J → ℝ) → ℝ) (i : 𝓞 K) (d : ↥P) (y : Y) (b : K → Bool)
    (hb : ∀ j, (if b j then (1:ℝ) else -1) = timedSign j y) :
    decodePayload e hp g (seedPayload e hq hp n y) (i : K) (d.val : K)
        (fun j => b ((i : K) + (d.val : K)*j.val)) =
      seedRead e (hp d) (seedFunction g) (timedShift e i y) := by
  rw [decodePayload,integralIndex_coe,integralIndex_coe,decodeIntegral,dite_eq_left d.property]
  exact entryRead_eq e (hp d) g i y b hb

end SarnakK.OrdinaryLaw
