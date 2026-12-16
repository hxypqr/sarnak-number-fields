module

public import SarnakK.DetectKBinomial
public import Mathlib.Combinatorics.Pigeonhole

/-! # Combining rational approximations and selecting one denominator -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators


variable {L j B D q m : ℕ} {x : ℝ}

def Bound (L j B : ℕ) (x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ Near (q*x) (B/(L:ℝ)^j)

theorem Bound.mono (h : Bound L j B x) (hle : B ≤ D) : Bound L j D x := by
  obtain ⟨q,hq,hq',hx⟩ := h
  exact ⟨q,hq,hq'.trans hle,hx.mono (by gcongr)⟩

theorem amplify (h : Near (q*x) (B/(L:ℝ)^j)) (hq : 0 < q) (hd : q ∣ m) (hm : m ≤ D) :
    Near (m*x) (D*B/(L:ℝ)^j) := by
  obtain ⟨r,rfl⟩ := hd
  have hr := (Nat.le_mul_of_pos_left r hq).trans hm
  rw [Nat.mul_comm q r,Nat.cast_mul,mul_assoc]
  apply (h.nat r).mono
  rw [← mul_div_assoc]
  gcongr

theorem joint {I : Type} (S : Finset I) (j : I → ℕ) (x : I → ℝ)
    (h : ∀ i ∈ S, Bound L (j i) B (x i)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B^S.card ∧
      ∀ i ∈ S, Near (q*x i) ((B:ℝ)^(S.card+1)/(L:ℝ)^j i) := by
  unfold Bound at h
  choose! m hm hm' hh using h
  let q := ∏ i ∈ S, m i
  have hq : 0 < q := Finset.prod_pos hm
  have hq' : q ≤ B^S.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod hm'
  refine ⟨q,hq,hq',?_⟩
  intro i hi
  rw [pow_succ,← Nat.cast_pow]
  exact amplify (hh i hi) (hm i hi) (Finset.dvd_prod_of_mem m hi) hq'

theorem common {A : Finset ℕ} (x : ℕ → ℝ) (hA : 0 < A.card) (hB : 0 < B)
    (h : ∀ i ∈ A, Bound L j B (x i)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∃ A' ⊆ A, A.card ≤ B*A'.card ∧
      ∀ i ∈ A', Near (q*x i) (B/(L:ℝ)^j) := by
  unfold Bound at h
  choose! m hm hm' hh using h
  have h₁ (i) (hi : i ∈ A) : m i ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hm i hi,hm' i hi⟩
  have hc : (Finset.Icc 1 B).card = B := by simp
  have h₂ : (Finset.Icc 1 B).card * ((A.card-1)/B) < A.card := by
    rw [hc]
    exact (Nat.mul_div_le _ _).trans_lt (by omega)
  obtain ⟨q,hq,hq'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to h₁ h₂
  obtain ⟨hq₀,hq₁⟩ := Finset.mem_Icc.mp hq
  refine ⟨q,hq₀,hq₁,A.filter (fun i => m i = q),Finset.filter_subset _ _,?_,?_⟩
  · rw [mul_comm]
    have := (Nat.div_lt_iff_lt_mul hB).mp hq'
    omega
  intro i hi
  obtain ⟨hi',rfl⟩ := Finset.mem_filter.mp hi
  exact hh i hi'

end SarnakK.PrimeTransfer.MarkWave.Weyl
