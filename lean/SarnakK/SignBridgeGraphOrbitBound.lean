module

public import SarnakK.SignBridgeGraphOrbit

/-!
# A fixed power of the side pays for all coefficient errors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev ColourMatrix

variable {e : Coordinates K} {p : Presentation} {M : Realization p} {s r D h : ℕ}

open MarkWave

theorem orbit_bound (P : Terms e) (r s : ℕ) :
    ∃ u : ℕ, ∀ᶠ h : ℕ in atTop, 1 ≤ h ∧ ∀ D : ℕ, D ≤ h →
      orbitCost r s D (P.radius h) ≤ (h:ℝ)^u := by
  let k := P.degree+1
  refine ⟨1+(2+(2+k*s+k)*s)+k,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ((s+1)^(r+r)*2*(s+1)),
    eventually_ge_atTop (Fintype.card P.index+1)] with h hh hl hr
  refine ⟨hh,?_⟩
  intro D hD
  have hR := zero_le_one.trans (P.one_le_radius hh)
  have h₁ : P.radius h ≤ (h:ℝ)^k := by
    unfold k
    rw [pow_succ',Terms.radius]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
  have h₂ : (lawCost r s D:ℝ) ≤ (h:ℝ)^2 := by
    have h : lawCost r s D ≤ h^2 := by
      refine le_trans ?_ ((Nat.mul_le_mul_right h hl).trans_eq (sq _).symm)
      unfold lawCost polyCost
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (show D+1 ≤ 2*h by omega))) (by ring_nf; exact le_rfl)
    exact_mod_cast h
  have h₃ : (D:ℝ) ≤ (h:ℝ)^1 := by rw [pow_one]; exact_mod_cast hD
  unfold orbitCost
  rw [pow_add (h:ℝ) (1+_) k,pow_add (h:ℝ) 1,pow_add (h:ℝ) 2,
    pow_mul (h:ℝ) _ s,pow_add (h:ℝ) (2+_) k,pow_add (h:ℝ) 2,pow_mul]
  gcongr

end SarnakK.PrimeTransfer.MarkGraph
