module

public import SarnakK.MixedKKaiPartnerStrips

/-!
# Full-box multiplicative tests on many comparable directions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)

variable {N k : ℕ}

def site (T : IdlK) (a r x t : 𝓞 K) := quot T.absNorm (a*r) + a*(x+t)

def Trace (e : Coordinates K) (N : ℕ) (I T : IdlK) (a b : 𝓞 K) (v : ℝ)
    (F : 𝓞 K → 𝓞 K → ℂ) :=
  (N:ℝ)^(1/4:ℝ) ≤ width N I ∧
  ∃ l : ℕ, 0 < l ∧ saving N v * width N I ≤ (l:ℝ) ∧ (l:ℝ) ≤ width N I ∧
    ∃ r ∈ stripResidues e T, ∃ x ∈ centredBox e (width N I / saving N v),
      saving N v * (l:ℝ)^dK < ‖∑ t ∈ cube e l, F (site T a r x t) (site T b r x t)‖

def TypeI (e : Coordinates K) (N : ℕ) (v L : ℝ) (W : 𝓞 K → ℂ) :=
  Family (saving N v) (fun I : IdlK => ∃ T a, Balanced L I T a ∧
    Narrow e N I v a ∧ Trace e N I T a a v (single W))

def TypeII (e : Coordinates K) (N : ℕ) (v L : ℝ) (W : 𝓞 K → ℂ) :=
  Family (saving N v) (fun I : IdlK => splitAt K N < I.absNorm ∧
    ∃ T a, Balanced L I T a ∧ Narrow e N I v a ∧
    ∃ G : Finset IdlK, saving N v * weight I < (G.card:ℝ) ∧
      ∀ J ∈ G, ∃ b : 𝓞 K, b ≠ 0 ∧ J*T = Ideal.span {b} ∧ Narrow e N I v b ∧
        Trace e N I T a b v (paired W))

end SarnakK.PrimeClasses.Kai.Vaughan
