module

public import SarnakK.CharBridgeRecNear

/-! # Gaps on prescribed scales in a dense set of shifts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators


variable {T L d : ℕ} {A : Finset ℕ}

private theorem gap_card (hd : 0 < d) (hT : 8*d ≤ T) (ht : T ≤ L)
    (hA : L ≤ d * A.card) :
    (L/T+1)*(T/(4*d)) < A.card := by
  have h₀ : 0 < T := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 4*d)
  calc
    4*d*((L/T+1)*(T/(4*d)))
        = (L/T+1)*(4*d*(T/(4*d))) := by ring
    _ ≤ (L/T+1)*T := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = T*(L/T)+T := by ring
    _ ≤ L+L := Nat.add_le_add (Nat.mul_div_le _ _) ht
    _ < 4*d*A.card := by rw [mul_assoc]; omega

private theorem gap_lower {i j B : ℕ} (hij : i < j) (he : i%B=j%B) :
    B ≤ j-i := by
  have hq : i/B < j/B := by
    by_contra! h
    have hf := Nat.mul_le_mul_left B h
    have hi := Nat.mod_add_div i B
    have hj := Nat.mod_add_div j B
    omega
  have hf := Nat.mul_le_mul_left B hq
  rw [Nat.mul_succ] at hf
  have hi := Nat.mod_add_div i B
  have hj := Nat.mod_add_div j B
  omega

theorem gap (hd : 0 < d) (hT : 8*d ≤ T) (ht : T ≤ L)
    (hs : A ⊆ Finset.range L) (hA : L ≤ d * A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i < j ∧ j-i ≤ T ∧ T ≤ 8*d*(j-i) := by
  have h₀ : 0 < T := by omega
  let B := T/(4*d)
  have hB : 0 < B := Nat.div_pos (by omega) (by omega)
  let F := fun i : ℕ => (i/T,i%B)
  have hF (i) (hi : i ∈ A) :
      F i ∈ Finset.range (L/T+1) ×ˢ Finset.range B := by
    have h := Nat.div_le_div_right (c := T) (Finset.mem_range.mp (hs hi)).le
    simp [F,Nat.lt_succ_of_le h,Nat.mod_lt i hB]
  have hc : (Finset.range (L/T+1) ×ˢ Finset.range B).card < A.card := by
    rw [Finset.card_product,Finset.card_range,Finset.card_range]
    exact gap_card hd hT ht hA
  have aux (i j : ℕ) (hij : i < j) (h : F i = F j) :
      j-i ≤ T ∧ T ≤ 8*d*(j-i) := by
    obtain ⟨hq,hr⟩ := Prod.mk.inj h
    constructor
    · have hi := Nat.mod_add_div i T
      have hj := Nat.mod_add_div j T
      have hj' := Nat.mod_lt j h₀
      rw [hq] at hi
      omega
    · have hu : T < 4*d*(B+1) := by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*d)).mp (Nat.lt_succ_self B)
      have hv := Nat.mul_le_mul_left (4*d) (gap_lower hij hr)
      rw [Nat.mul_succ] at hu
      rw [show 8*d*(j-i) = 2*(4*d*(j-i)) by ring]
      omega
  obtain ⟨i,hi,j,hj,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hF
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i,hi,j,hj,hij,aux i j hij he⟩
  · exact ⟨j,hj,i,hi,hji,aux j i hji he.symm⟩

end SarnakK.PrimeTransfer.MarkWave.Weyl
