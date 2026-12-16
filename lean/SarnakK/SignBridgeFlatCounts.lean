module

public import SarnakK.SignBridgeFlatGrid

/-!
# Summing the covered vertices and prescribed edges
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

def box (a : ↥A → ι → ℝ) (K : ℝ) (p : ι → ℤ) :=
  Finset.univ.filter fun x => ‖a x - centre K p‖ ≤ 2*K

def internal (H : Finset ((↥A × J) × (↥A × J)))
    (a : ↥A → ι → ℝ) (K : ℝ) (p : ι → ℤ) :=
  induced H SimLift.projected ((box a K p).image Subtype.val)

theorem in_box (a : ↥A → ι → ℝ) (K : ℝ) (p : ι → ℤ) (x : ↥A) :
    x.val ∈ (box a K p).image Subtype.val ↔ ‖a x - centre K p‖ ≤ 2*K := by
  simp [box]

theorem internal_mem (a : ↥A → ι → ℝ) (K : ℝ) (p : ι → ℤ) (g : (↥A × J) × (↥A × J)) :
    g ∈ internal H a K p ↔ g ∈ H ∧
      ‖a g.1.1 - centre K p‖ ≤ 2*K ∧ ‖a g.2.1 - centre K p‖ ≤ 2*K := by
  simp only [internal,induced,SimLift.projected,Finset.mem_filter,in_box]

theorem box_sum (a : ↥A → ι → ℝ) (hk : 0 < K) (S : Finset (ι → ℤ)) :
    (∑ p ∈ S, ((box a K p).card:ℝ)) ≤ overlap ι * A.card := by
  have hu : (∑ p ∈ S, (box a K p).card) =
      ∑ x : ↥A, (S.filter fun p => ‖a x - centre K p‖ ≤ 2*K).card := by
    simp only [box,Finset.card_filter]
    rw [Finset.sum_comm]
  rw [← Nat.cast_sum,hu,Nat.cast_sum,mul_comm (overlap ι)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun x _ => box_overlap hk (a x) S

theorem internal_sum (a : ↥A → ι → ℝ) (hk : 0 < K)
    (hd : ∀ g ∈ H, ‖a g.1.1 - a g.2.1‖ ≤ K) :
    (H.card:ℝ) ≤ ∑ p ∈ Finset.univ.image (cell K ∘ a), ((internal H a K p).card:ℝ) := by
  let S := Finset.univ.image (cell K ∘ a)
  have hs : H ⊆ S.biUnion (internal H a K) := by
    intro g hg
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ g.1.1),
      (internal_mem a K _ g).mpr ⟨hg,?_,?_⟩⟩
    · exact (centre_close hk _).trans (by linarith)
    have hh := hd g hg
    rw [norm_sub_rev] at hh
    have h := dist_triangle (a g.2.1) (a g.1.1) (centre K (cell K (a g.1.1)))
    simp only [dist_eq_norm] at h
    exact h.trans ((add_le_add hh (centre_close hk _)).trans_eq (two_mul K).symm)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le)

end SarnakK.Flatten
