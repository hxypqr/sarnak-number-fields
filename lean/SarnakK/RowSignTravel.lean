module

public import SarnakK.WalkData
public import SarnakK.RowSignPreserve

/-!
# Terminal inputs on every retained component of the lifting process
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

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

variable {A : Stage e r} {W : EdgeBook e r I P}
    {z : 𝓞 K → MvPolynomial (Fin (Module.finrank ℚ K)) ℝ}
    {T E : ℝ} {k : ℕ}


open Filter Hecke OrbitOrders

theorem dyadic_growth (e : Coordinates K) (d : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ (B : BallSupply K) (P : Finset (𝓞 K)), P ⊆ B.T (2^u) →
      ∀ j : Fin d, Growth (allPull e d j) P (j.val+1) (((2^u:ℕ):ℝ)^(d+1)) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually (all_growth e d)

theorem Route.restrict {X : Finset (𝓞 K)} {ℓ : ℕ} (h : Route P S t D ℓ) (hs : X ⊆ S) :
    Route P X t D ℓ := by
  obtain ⟨b,h₀,h₁,h₂⟩ := h.count
  refine ⟨h.positive,h.one,⟨b,h₀,h₁,?_⟩,h.removal⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
    (Nat.cast_nonneg _)).trans_lt h₂

theorem TerminalData.restrict {Q : ℝ} {b : ℕ} {F : Arcs I P} {X : Finset (𝓞 K)}
    (h : TerminalData G S t U Q D E d b n) (hf : F ⊆ G) (hs : X ⊆ S) :
    TerminalData F X t U Q D E d b n := by
  obtain ⟨ℓ,hr,hc⟩ := h.walk
  refine ⟨?_,h.nonneg,⟨ℓ,hr.restrict hs,hc⟩,?_,h.prime⟩
  · intro m hm hm' H ξ J' hj
    exact h.spread m hm hm' H ξ J' (hj.trans hf)
  intro j
  have hu := h.nonneg
  refine le_trans ?_ (h.cost j)
  gcongr

theorem EdgeBook.Valid.restrict {F : Arcs I P} (h : W.Valid A G T k) (hf : F ⊆ G) :
    W.Valid A F T k := fun a ha => h a (hf ha)

theorem EdgeBook.ErrorBound.restrict {F : Arcs I P} (h : W.ErrorBound G z d E) (hf : F ⊆ G) :
    W.ErrorBound F z d E := fun a ha => h a (hf ha)

end SarnakK.SimLift
