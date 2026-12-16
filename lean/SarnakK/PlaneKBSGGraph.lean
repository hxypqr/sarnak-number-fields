module

public import SarnakK.PlaneKBSGEnergy

/-!
# Extracting a partial frequency graph with small doubling
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] (ψ : G → AddChar G ℂ)

theorem extract_with {α : Type} [AddCommGroup α] [DecidableEq α] {A : Finset α}
    {N δ : ℝ} (hA : (A.card:ℝ) ≤ N) (hN : 0 < N) (hd : 0 < δ)
    (he : δ*N^3 ≤ (A.addEnergy A:ℝ)) :
    ∃ B ⊆ A, δ*N/8 ≤ (B.card:ℝ) ∧
      ((B-B).card:ℝ) ≤ (2^21/δ^9)*N ∧ ((B+B).card:ℝ) ≤ (2^45/δ^19)*N := by
  rename_i i
  have h : i = Classical.typeDecidableEq α := Subsingleton.elim _ _
  cases h
  exact BSG.extract hA hN hd he

set_option maxHeartbeats 1100000 in
theorem small_graph {H : Set G} {δ : ℝ} (hδ : 0 < δ) (he : δ ≤ graphEnergy ψ H) :
    ∃ A : Finset G, (∀ x ∈ A, x ∈ H) ∧ δ*Fintype.card G/8 ≤ (A.card:ℝ) ∧
      let X := A.image (fun x => (x,ψ x))
      ((X-X).card:ℝ) ≤ (2^21/δ^9)*Fintype.card G ∧
        ((X+X).card:ℝ) ≤ (2^45/δ^19)*Fintype.card G := by
  obtain ⟨B,hB,hb,hd,hs⟩ := extract_with (Nat.cast_le.mpr (graph_size ψ H))
    (by positivity) hδ
    ((mul_le_mul_of_nonneg_right he (by positivity)).trans (energy_graph_le ψ H))
  let A := B.image Prod.fst
  have h (b) (ht : b ∈ B) : b.1 ∈ H ∧ vertex ψ b.1 = b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB ht)
    exact ⟨(mem_filter.mp hx).2,rfl⟩
  have heq : A.image (fun x => (x,ψ x)) = B := by
    rw [show A = B.image Prod.fst from rfl,image_image]
    exact image_congr (g:=id) (fun b ht => (h b ht).2) |>.trans image_id
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,ht,rfl⟩ := mem_image.mp hx
    exact (h b ht).1
  · exact hb.trans (Nat.cast_le.mpr (show B.card ≤ A.card from heq.symm ▸ card_image_le))
  rw [heq]
  exact ⟨hd,hs⟩

end SarnakK.Hecke.CoordinateInverse.Derivative
