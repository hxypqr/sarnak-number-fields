module

public import SarnakK.CharBridgeRecTensor

/-! # Bounds on the determining grid for each homogeneous term -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

variable {j s : ℕ}

def sampleHeight (e : Coordinates K) (s : ℕ) : ℕ := s+1 + ∑ i, (e 1 i).natAbs

theorem sample_bound {x : 𝓞 K} (h : Samples e s x) (i : Fin dK) :
    |(e x i:ℝ)| ≤ sampleHeight e s := by
  have hn : (e x i).natAbs ≤ sampleHeight e s := by
    rcases h with rfl|rfl|h
    · exact le_trans (Finset.single_le_sum (f := fun j => (e 1 j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (Nat.le_add_left _ _)
    · simp
    · obtain ⟨h₀,h₁⟩ := h i
      unfold sampleHeight
      omega
  simpa using (Nat.cast_le (α := ℝ)).mpr hn

theorem mono_bound {x : 𝓞 K} (h : Samples e s x) (v : Fin j → Fin dK) :
    |(mono e v x:ℝ)| ≤ (sampleHeight e s : ℝ)^j := by
  rw [mono, Int.cast_prod, Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => abs_nonneg _) (fun i _ => sample_bound h (v i))

theorem diag_error {a b : (Fin j → Fin dK) → ℝ} {L ε : ℝ} (hL : 0 ≤ L)
    (h : ∀ v, L * |a v - b v| ≤ ε) {x : 𝓞 K} (hx : Samples e s x) :
    L * |diag e a x - diag e b x| ≤
      (dK:ℝ)^j * (ε * (sampleHeight e s : ℝ)^j) := by
  rw [diag,diag,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hL).trans ?_
  rw [Finset.mul_sum]
  have ha (v : Fin j → Fin dK) :
      L * |a v * (mono e v x:ℝ) - b v * mono e v x| ≤
      ε * (sampleHeight e s : ℝ)^j := by
    rw [← sub_mul,abs_mul,← mul_assoc]
    exact mul_le_mul (h v) (mono_bound hx v) (abs_nonneg _) ((mul_nonneg hL (abs_nonneg _)).trans (h v))
  simpa [Fintype.card_fun] using Finset.sum_le_sum (s := Finset.univ) (fun v _ => ha v)

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport