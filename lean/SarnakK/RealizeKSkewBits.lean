module

public import SarnakK.RealizeKSkewTests
public import SarnakK.PlaneKUnitProduct

/-!
# Binary combinations of triangular symmetry witnesses

The earliest differing bit separates two products. All later factors
together cost at most half the diagonal separation. This gives 2^L
separated rows from L witnesses.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {φ : G → AddChar G ℂ}
  {S : Finset (AddChar G ℂ)} {L : ℕ} {ρ ε : ℝ}

theorem first_bit {a b : Fin L → Bool} (hne : a ≠ b) :
    ∃ k, a k ≠ b k ∧ ∀ i, i < k → a i = b i := by
  let s := Finset.univ.filter fun i => a i ≠ b i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hs : s.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  exact ⟨s.min' hs,(Finset.mem_filter.mp (s.min'_mem hs)).2,fun i hi =>
    of_not_not fun h => (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)).not_gt hi⟩

def selectFactor (z : Fin L → ℂ) (a : Fin L → Bool) (i : Fin L) :=
  if a i then z i else 1

theorem first_product {z : Fin L → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hε : 0 < ε)
    {a b : Fin L → Bool} {k : Fin L} (hk : a k ≠ b k) (hl : ∀ i, i < k → a i = b i)
    (hd : ε < ‖z k - 1‖) (ht : ∀ i, k < i → ‖z i - 1‖ ≤ ε/(2*L:ℝ)) :
    ε/2 ≤ ‖(∏ i, selectFactor z a i) - ∏ i, selectFactor z b i‖ := by
  let A := selectFactor z a
  let B := selectFactor z b
  let C (i : Fin L) := if i = k then B i else A i
  have ha (i) : ‖A i‖ = 1 := by unfold A selectFactor; split <;> simp [hz]
  have hb (i) : ‖B i‖ = 1 := by unfold B selectFactor; split <;> simp [hz]
  have hc (i) : ‖C i‖ = 1 := by unfold C; split <;> simp [ha,hb]
  have he : ‖(∏ i, A i) - ∏ i, C i‖ = ‖z k - 1‖ := by
    rw [← Finset.mul_prod_erase _ A (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ C (Finset.mem_univ k)]
    have he : ∏ i ∈ Finset.univ.erase k, C i = ∏ i ∈ Finset.univ.erase k, A i :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    rw [he,← sub_mul,norm_mul,product_norm ha,mul_one,show C k = B k by simp [C]]
    cases h : a k <;> cases h' : b k <;> simp [A,B,selectFactor,h,h',norm_sub_rev (1:ℂ)] at hk ⊢
  have hp (i : Fin L) : ‖C i - B i‖ ≤ ε/(2*L:ℝ) := by
    rcases lt_trichotomy i k with hi|rfl|hi
    · simp [C,hi.ne,A,B,selectFactor,hl _ hi]; positivity
    · simp [C]; positivity
    rw [show C i = A i from ite_eq_right hi.ne']
    unfold A B selectFactor
    split <;> split
    · rw [sub_self,norm_zero]; positivity
    · exact ht _ hi
    · rw [norm_sub_rev]; exact ht _ hi
    rw [sub_self,norm_zero]; positivity
  have hb' := product_distance hc hb hp Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hb'
  have hL : 0 < L := Nat.zero_lt_of_lt k.isLt
  rw [show (L:ℝ) * (ε/(2*L:ℝ)) = ε/2 by field_simp] at hb'
  have hm := norm_sub_le_norm_sub_add_norm_sub (∏ i, A i) (∏ i, B i) (∏ i, C i)
  rw [he,norm_sub_rev (∏ i, B i)] at hm
  change _ ≤ ‖(∏ i, A i) - ∏ i, B i‖
  linarith

end SarnakK.Hecke.CoordinateInverse.Derivative
