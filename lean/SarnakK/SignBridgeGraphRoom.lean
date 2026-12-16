module

public import SarnakK.SignBridgeGraphReindex
public import SarnakK.RaisingBridgeBoxRoom
public import SarnakK.RaisingBridgeMarkRoom

/-!
# Room for the enlarged boxes attached to the original family
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 700000 in
theorem expanded_room (e : Coordinates K) {L β : ℝ} (hL : 1 < L)
    (hβ : 0 < β) (R : ℝ) (B J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {a b i u H : ℕ}, MarkedWindow a b B J i u H X →
    (∀ z ∈ annulus K L X, ∀ n, n-z ∈ centredBox e (β*H) → n ∈ annulus K (2*L) X) ∧
    (∀ z ∈ annulus K (2*L) X, ∀ v ∈ cube e (enlargement β*H),
      z+v ∈ annulus K (2*(2*L)) X) ∧
    2*(2*((2^u:ℕ):ℝ))*(R*(enlargement β*H : ℕ)) < X/(2*L) := by
  have hL' : 1 < 2*L := by linarith
  obtain ⟨δ,hδ,h⟩ := centred_inside e hL hβ
  obtain ⟨T,ht⟩ := eventually_atTop.1 (slide_inside e hL')
  let E : ℝ := enlargement β
  have he : 0 < E := Nat.cast_pos.mpr (enlargement_pos β)
  let D := 4*R*E*(2*L)
  filter_upwards [log_room δ⁻¹ J,log_room (T*E) J,log_room (D+1) (B+J),
    eventually_gt_atTop (1:ℝ)] with X h₁ h₂ h₃ hx
  intro a b i u H hw
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hw.side_lower
  have hp := mul_pos he hH
  refine ⟨h X H (zero_lt_one.trans hx) hH ((inv_mul_le_iff₀ hδ).mp
    ((le_div_iff₀ hH).mp (h₁ _ hH hw.side_upper))),?_,?_⟩
  · have hte : T ≤ X/((enlargement β*H : ℕ):ℝ) := by
      rw [Nat.cast_mul,le_div_iff₀ hp,← mul_assoc]
      exact (le_div_iff₀ hH).mp (h₂ _ hH hw.side_upper)
    have hn := Nat.mul_pos (enlargement_pos β) (Nat.cast_pos.mp hH)
    have hs := ht _ hte _ hn
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'] at hs
    exact hs
  have hz : 0 < (2:ℝ)^u*H := by positivity
  have ht' := h₃ _ hz (by
    rw [pow_add]
    exact mul_le_mul hw.large_upper hw.side_upper hH.le
      (pow_nonneg (Real.log_pos hx).le _))
  rw [lt_div_iff₀ (by linarith : 0 < 2*L)]
  push_cast
  refine lt_of_eq_of_lt ?_ ((lt_div_iff₀ hz).mp
    (lt_of_lt_of_le (lt_add_one D) ht'))
  unfold D E
  ring

end SarnakK.PrimeTransfer.MarkGraph
