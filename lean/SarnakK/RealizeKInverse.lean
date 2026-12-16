module

public import SarnakK.RealizeKList
public import SarnakK.InverseOrders

/-!
# A single pointwise inverse input suffices

For the Gowers inverse theorem we keep the coordinate form of the
external input explicit. It is enough at cofinally many orders, with
one nilsequence for the given function. The finite lists, presentation
bounds, coherent models and bounded order across each initial segment
are consequences. The table hypotheses still require a rational
adapted-coordinate version of the inverse theorem.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Malcev PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

namespace CoordinateInverse

def Pointwise (k s C : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → s ≤ budget C z ∧
    ∀ N : ℕ, budget C z ≤ N → ∀ f : ℤ → ℝ, (∀ n, |f n| ≤ 1) →
      (z:ℝ)⁻¹ / 2 ≤ boxUniformity (intSegment N) k f →
      ∃ r ≤ budget C z, ∃ T : Table r s (budget C z), ∃ w : ℤ → ℂ, Covers T w ∧
        (budget C z : ℝ)⁻¹ ≤ ‖𝔼 n ∈ intSegment N, (f n:ℂ) * conj (w n)‖

theorem Pointwise.inverse {k s C m : ℕ} (h : Pointwise k s C)
    (hm : 0 < m) (hk : m ≤ k) : QuantitativeInverseAt (Available s) m := by
  refine ⟨C+3,?_⟩
  intro z hz
  obtain ⟨hs,hz'⟩ := h z hz
  obtain ⟨Γ,hΓ,ht⟩ := finite_list hs
  refine ⟨Γ,fun p hp => (hΓ p hp).1,fun p hp => (hΓ p hp).2,?_⟩
  intro N hN f hf hu
  have hN' := (budget_le C z).trans hN
  have hb : 0 < budget C z := lt_of_lt_of_le (by decide : 0 < 2) (budget_two C z)
  obtain ⟨r,hr,T,w,hw,hcorr⟩ := hz' N hN' f hf
    ((div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2)).trans
      (interval_order_compare (hb.trans_le hN') hm hk f))
  obtain ⟨p,hp,hpw⟩ := ht r hr T
  obtain ⟨F,hF,x,hx,he⟩ := hpw w hw
  refine ⟨p,hp,F,hF,x,hx,?_⟩
  simp only [he]
  refine le_trans ?_ hcorr
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr (budget_le C z))

end CoordinateInverse

/-- The pointwise coordinate input is allowed to skip arbitrary
orders so long as the orders it covers are unbounded. -/
def CoordinateInverse : Prop :=
  ∀ n : ℕ, ∃ k ≥ n, ∃ s C : ℕ, CoordinateInverse.Pointwise k s C

namespace CoordinateInverse

theorem reduction (hi : CoordinateInverse) :
    ∃ Ψ : ℕ → Presentation → ℕ → Prop, InverseOrders Ψ ∧
      ∃ R : Realizes (AnyOrder Ψ), Sized R ∧ BoundedOrders R := by
  choose k hk τ C h using hi
  refine ⟨family τ,?_,realize τ,sized τ,bounded τ⟩
  intro n hn
  exact (h n).inverse (by omega : 0 < n) (hk n)

end CoordinateInverse
end SarnakK.Hecke
