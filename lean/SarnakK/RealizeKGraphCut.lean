module

public import SarnakK.RealizeKDerivativeFamily

/-!
# A polynomial-cost cut of a family of nonzero characters

For every finite family of nonzero characters, there is one evaluation
point where at most two thirds of the family has real part at least
one half. At that point a fixed finite cover of the circle gives a
large cluster with small diameter.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem character_cut (S : Finset (AddChar G ℂ)) (hS : ∀ χ ∈ S, χ ≠ 0) :
    ∃ z : G, 3 * (S.filter fun χ => (1:ℝ)/2 ≤ (χ z).re).card ≤ 2 * S.card := by
  let w (z : G) := ∑ χ ∈ S, (χ z).re
  have hw : ∑ z, w z = 0 := by
    unfold w
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ hχ => ?_
    rw [← Complex.re_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr (hS _ hχ),Complex.zero_re]
  obtain ⟨z,hz⟩ : ∃ z, w z ≤ 0 := by
    by_contra! h
    exact (Finset.sum_pos (fun z _ => h z) Finset.univ_nonempty).ne' hw
  refine ⟨z,?_⟩
  have hp (χ : AddChar G ℂ) :
      (if (1:ℝ)/2 ≤ (χ z).re then (3:ℝ) else 0) ≤ 2 + 2 * (χ z).re := by
    have hn := Complex.abs_re_le_norm (χ z)
    rw [AddChar.norm_apply] at hn
    split <;> linarith [(abs_le.mp hn).1]
  have hs := Finset.sum_le_sum (s := S) fun χ _ => hp χ
  rw [← Finset.sum_filter,Finset.sum_const,Finset.sum_add_distrib,Finset.sum_const,
    ← Finset.mul_sum] at hs
  simp only [nsmul_eq_mul] at hs
  unfold w at hz
  have he : (3:ℝ) * (S.filter fun χ => (1:ℝ)/2 ≤ (χ z).re).card ≤ 2*S.card := by linarith
  exact_mod_cast he

def CircleCover (m : ℕ) (V : Finset ℂ) : Prop :=
  V.Nonempty ∧ ∀ x : ℂ, ‖x‖ = 1 → ∃ a ∈ V, ‖x-a‖ ≤ 1/(4*m:ℝ)

theorem circle_cover {m : ℕ} (hm : 0 < m) : ∃ V, CircleCover m V := by
  obtain ⟨T,hT,ht⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℂ) 1).totallyBounded (1/(4*m:ℝ)) (by positivity)
  have h (x : ℂ) (hx : ‖x‖ = 1) : ∃ a ∈ hT.toFinset, ‖x-a‖ ≤ 1/(4*m:ℝ) := by
    have hp : x ∈ Metric.closedBall (0:ℂ) 1 := by simpa using hx.le
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (ht hp)
    obtain ⟨ha,he⟩ := Set.mem_iUnion.mp ha
    rw [Metric.mem_ball,dist_eq_norm] at he
    exact ⟨a,hT.mem_toFinset.mpr ha,he.le⟩
  obtain ⟨a,ha,_⟩ := h 1 norm_one
  exact ⟨hT.toFinset,⟨a,ha⟩,h⟩

theorem CircleCover.cluster {m : ℕ} {V : Finset ℂ} (hv : CircleCover m V)
    (A : Finset G) (ψ : G → AddChar G ℂ) (z : G) :
    ∃ B ⊆ A, A.card ≤ V.card * B.card ∧ ∀ x ∈ B, ∀ y ∈ B,
      ‖ψ x z - ψ y z‖ ≤ 1/(2*m:ℝ) := by
  let cell (a : ℂ) := A.filter fun x => ‖ψ x z - a‖ ≤ 1/(4*m:ℝ)
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image V (fun a => (cell a).card) hv.1
  refine ⟨cell a,Finset.filter_subset _ _,?_,?_⟩
  · have hsub : A ⊆ V.biUnion cell := by
      intro x hx
      obtain ⟨b,hb,h⟩ := hv.2 (ψ x z) (AddChar.norm_apply _ _)
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hx,h⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hmax).trans (by simp)))
  intro x hx y hy
  have ha := (Finset.mem_filter.mp hx).2
  have hb := (Finset.mem_filter.mp hy).2
  have hc := norm_sub_le_norm_sub_add_norm_sub (ψ x z) a (ψ y z)
  rw [norm_sub_rev a] at hc
  refine hc.trans ((add_le_add ha hb).trans ?_)
  have he : 1/(4*m:ℝ) + 1/(4*m:ℝ) = 1/(2*m:ℝ) := by ring
  exact he.le

end SarnakK.Hecke.CoordinateInverse.Derivative
