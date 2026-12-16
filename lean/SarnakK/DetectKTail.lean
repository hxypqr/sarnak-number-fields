module

public import SarnakK.DetectKApprox

/-! # Subtracting known higher coefficients from finite differences -/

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


variable {L h d j q : ℕ} {W : ℝ} {x : ℝ} {f : 𝓞 K → ℝ}

def tailCost (d j : ℕ) := 1 + ∑ i ∈ Finset.range (d-j), (i+2+j).choose j

theorem sum_near {I : Type} (S : Finset I) (x ε : I → ℝ)
    (h : ∀ i ∈ S, Near (x i) (ε i)) :
    Near (∑ i ∈ S, x i) (∑ i ∈ S, ε i) := by
  unfold Near at h
  choose! n hn using h
  refine ⟨∑ i ∈ S, n i,?_⟩
  rw [Int.cast_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hn)

theorem term_near (hL : 0 < L) (hh : h ≤ L) (hW : 0 ≤ W)
    {k : ℕ} (c : ℕ) (hx : Near ((q:ℝ)*x) (W/(L:ℝ)^(k+j))) :
    Near ((q:ℝ)*(c*x*(h:ℝ)^k)) (c*(W/(L:ℝ)^j)) := by
  have ht := hx.nat (c*h^k)
  rw [Nat.cast_mul,Nat.cast_pow,show (c:ℝ)*h^k*(q*x) = q*(c*x*h^k) by ring] at ht
  apply ht.mono
  rw [pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg c)
  calc
    _ ≤ (L:ℝ)^k * (W / ((L:ℝ)^k * L^j)) := by gcongr
    _ = W/(L:ℝ)^j := by field_simp

theorem delta_near (hL : 0 < L) (hh : h ≤ L) (hW : 0 ≤ W)
    (hf : (Terms.monomials e (d+1)).Spans f) (hj : j ≤ d)
    (v : 𝓞 K)
    (high : ∀ i ∈ Finset.range (d-j), Near (q*part (d+1) (i+2+j) f v)
      (W/(L:ℝ)^(i+2+j)))
    (hd : Near (q*part d j (delta f (h • v)) v) (W/(L:ℝ)^j)) :
    Near ((h:ℝ)*(q*((j:ℝ)+1)*part (d+1) (j+1) f v))
      (tailCost d j*W/(L:ℝ)^j) := by
  have ht := sum_near (Finset.range (d-j))
    (fun i => (q:ℝ)*(((i+2+j).choose j:ℝ) * part (d+1) (i+2+j) f v * (h:ℝ)^(i+2)))
    (fun i => ((i+2+j).choose j:ℝ) * (W/(L:ℝ)^j))
    (fun i hi => term_near hL hh hW _ (high i hi))
  rw [part_delta hf hj,mul_add,Finset.mul_sum] at hd
  have he := hd.sub ht
  rw [add_sub_cancel_right,← Finset.sum_mul] at he
  convert he using 1
  · ring
  unfold tailCost
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  ring

end SarnakK.PrimeTransfer.MarkWave.Weyl
