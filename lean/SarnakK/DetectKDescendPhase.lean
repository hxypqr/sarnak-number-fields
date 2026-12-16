module

public import SarnakK.DetectKScale

/-! # Descending from higher powers to an individual directional coefficient -/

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


variable {L j d B D : ℕ} {f : 𝓞 K → ℝ} {A : Finset ℕ}

def stepCost (d j D B : ℕ) :=
  gainCost (D*B) (B^(d-j+1)*(j+1)) (tailCost d j*B^(d-j+2))

set_option maxHeartbeats 700000 in
theorem descend (hD : 0 < D) (hB : 0 < B) (hj : 0 < j) (hj' : j ≤ d)
    (hl : stepCost d j D B ≤ L)
    (hf : (Terms.monomials e (d+1)).Spans f) (v : 𝓞 K)
    (hs : A ⊆ Finset.range L) (hA : L ≤ D*A.card)
    (high : ∀ k, j+1 < k → k ≤ d+1 → Bound L k B (part (d+1) k f v))
    (hit : ∀ h ∈ A, Bound L j B (part d j (delta f (h • v)) v)) :
    Bound L (j+1) (stepCost d j D B) (part (d+1) (j+1) f v) := by
  have hL : 0 < L := lt_of_lt_of_le (by unfold stepCost gainCost; positivity) hl
  have hc : 0 < A.card := Nat.pos_of_mul_pos_left (hL.trans_le hA)
  obtain ⟨a,ha,ha',A',hs',hc',hh⟩ :=
    common (fun h => part d j (delta f (h • v)) v) hc hB hit
  obtain ⟨b,hb,hb',hg⟩ := joint (Finset.range (d-j)) (fun i => i+2+j)
    (fun i => part (d+1) (i+2+j) f v) (L := L) (B := B)
    (fun i hi => high _ (by omega) (by have := Finset.mem_range.mp hi; omega))
  rw [Finset.card_range] at hb' hg
  have hab : a*b ≤ B^(d-j+1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul hb' ha'
  refine gain (q := a*b*(j+1)) (by positivity) hj hl (by positivity)
    (Nat.mul_le_mul_right _ hab) (hs'.trans hs)
    (hA.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left D hc')) ?_
  intro h h'
  have hr : h ≤ L := (Finset.mem_range.mp (hs (hs' h'))).le
  rw [Nat.cast_mul (a*b),Nat.cast_add,Nat.cast_one,Nat.cast_mul (tailCost d j),Nat.cast_pow]
  apply delta_near hL hr (by positivity) hf hj' v
  · intro i hi
    have ht := (hg i hi).nat a
    rw [← mul_assoc,← Nat.cast_mul,← mul_div_assoc] at ht
    apply ht.mono
    rw [show d-j+2 = d-j+1+1 from rfl,pow_succ (B:ℝ) (d-j+1),mul_comm _ (B:ℝ)]
    gcongr
  have ht := (hh h h').nat b
  rw [← mul_assoc,mul_comm (b:ℝ),← Nat.cast_mul,← mul_div_assoc] at ht
  apply ht.mono
  have hw : b*B ≤ B^(d-j+2) := by
    refine (Nat.mul_le_mul_right B hb').trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hB (by omega)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Weyl
