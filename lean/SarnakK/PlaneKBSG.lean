module

public import SarnakK.PlaneKBSGPaths

/-!
# A quantitative Balog–Szemerédi–Gowers theorem

The normalization parameter N can exceed the size of A. This is useful
for a graph defined only on a subset of a finite additive group.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.BSG
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] {δ N : ℝ} {A X S B : Finset G}

theorem small_difference (hN : 0 < N) (hd : 0 < δ)
    (hX : (X.card:ℝ) ≤ 2*N/δ) (hS : δ*N/4 ≤ (S.card:ℝ))
    (hB : B ⊆ keep A X S (δ^2*N/128)) :
    ((B-B).card:ℝ) ≤ (2^21/δ^9)*N := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ*N/8 * (δ^2*N/128)^2)
  calc
    _ ≤ ((B-B).card:ℝ) * ((S.card:ℝ)/2 * (δ^2*N/128)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ (X.card:ℝ)^4 := diff_count (by positivity) hB
    _ ≤ (2*N/δ)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX _
    _ = _ := by field_simp; ring

theorem small_sum (hN : 0 < N) (hd : 0 < δ)
    (hB : δ*N/8 ≤ (B.card:ℝ)) (h : ((B-B).card:ℝ) ≤ (2^21/δ^9)*N) :
    ((B+B).card:ℝ) ≤ (2^45/δ^19)*N := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ*N/8)
  calc
    _ ≤ ((B+B).card:ℝ) * B.card := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
    _ ≤ ((B-B).card:ℝ)^2 := by
      rw [sq]
      exact_mod_cast Finset.ruzsa_triangle_inequality_add_sub_sub B B B
    _ ≤ ((2^21/δ^9)*N)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h _
    _ = _ := by field_simp; ring

theorem extract (hA : (A.card:ℝ) ≤ N) (hN : 0 < N) (hd : 0 < δ)
    (he : δ*N^3 ≤ (A.addEnergy A:ℝ)) :
    ∃ B ⊆ A, δ*N/8 ≤ (B.card:ℝ) ∧
      ((B-B).card:ℝ) ≤ (2^21/δ^9)*N ∧ ((B+B).card:ℝ) ≤ (2^45/δ^19)*N := by
  let X := popular A (δ*N/2)
  obtain ⟨S,hS,h₀,h₁⟩ := neighbourhood hA hN hd (popular_edges hA hN hd he)
  let B := keep A X S (δ^2*N/128)
  have hh : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) h₀
  have hb : δ*N/8 ≤ (B.card:ℝ) := (show δ*N/8 ≤ (S.card:ℝ)/2 by linarith).trans (keep_size hh h₁)
  have hdiff := small_difference (B:=B) (A:=A) hN hd (popular_size hA hN hd) h₀ Subset.rfl
  exact ⟨B,(filter_subset ..).trans hS,hb,hdiff,small_sum hN hd hb hdiff⟩

end SarnakK.Hecke.CoordinateInverse.BSG
