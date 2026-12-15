module

public import SarnakK.OverlapGraph

/-!
# Aligning the sums at different centres

One unit scalar per centre aligns the opened sums, simultaneously for
all prime labels. In the overlap expansion each pair then carries just
one common unit factor for the marked and unmarked sums. In particular
the error of removing a mark can be measured on the original tests.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical BigOperators ComplexConjugate

theorem unit_phase (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ w * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_pos_iff.mpr hz).ne']

variable {I L X α : Type} [Fintype X]

theorem align_phases [Fintype I] [Fintype L] (v : I × L → X → ℂ)
    (ν : X → ℝ) (u : X → ℂ) :
    ∃ c : I → ℂ, (∀ i, ‖c i‖ = 1) ∧
      (∑ i, ‖∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)‖) =
        ‖∑ x, (ν x : ℂ) * u x * (∑ a : I × L, c a.1 * v a x)‖ := by
  let A (i : I) := ∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)
  choose c hc he using fun i => unit_phase (A i)
  refine ⟨c, hc, ?_⟩
  have hsum : (∑ x, (ν x : ℂ) * u x * (∑ a : I × L, c a.1 * v a x)) =
      ((∑ i, ‖A i‖ : ℝ) : ℂ) := by
    calc
      _ = ∑ x, ∑ i, c i * ((ν x : ℂ) * u x * (∑ q, v (i,q) x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (ν x : ℂ) * u x * (∑ q, c i * v (i,q) x) = _
        rw [← Finset.mul_sum, mul_left_comm]
      _ = ∑ i, c i * A i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => he i
  have hpos : 0 ≤ ∑ i, ‖A i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change (∑ i, ‖A i‖) = _
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hpos]

variable (v : α → X → ℂ) (c : α → ℂ)

theorem plain_phase (e : α × α) :
    plain (fun a x => c a * v a x) e = (c e.1 * conj (c e.2)) * plain v e := by
  unfold plain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul]
  ring

theorem weighted_phase (ν : X → ℝ) (e : α × α) :
    weighted (fun a x => c a * v a x) ν e =
      (c e.1 * conj (c e.2)) * weighted v ν e := by
  unfold weighted
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul]
  ring

theorem norm_plain_phase (hc : ∀ a, ‖c a‖ = 1) (e : α × α) :
    ‖plain (fun a x => c a * v a x) e‖ = ‖plain v e‖ := by
  rw [plain_phase, norm_mul, norm_mul, Complex.norm_conj, hc, hc, one_mul, one_mul]

theorem norm_error_phase (hc : ∀ a, ‖c a‖ = 1) (ν : X → ℝ) (e : α × α) :
    ‖weighted (fun a x => c a * v a x) ν e - plain (fun a x => c a * v a x) e‖ =
      ‖weighted v ν e - plain v e‖ := by
  rw [weighted_phase, plain_phase, ← mul_sub, norm_mul, norm_mul, Complex.norm_conj,
    hc, hc, one_mul, one_mul]

variable [Fintype α]

theorem active_phase (hc : ∀ a, ‖c a‖ = 1) :
    active (fun a x => c a * v a x) = active v := by
  have hn (a : α) : c a ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  have hiff (a : α) (x : X) : c a * v a x ≠ 0 ↔ v a x ≠ 0 := by
    exact ⟨fun h he => h (by rw [he, mul_zero]), mul_ne_zero (hn a)⟩
  simp only [active, hiff]

theorem graph_phase (hc : ∀ a, ‖c a‖ = 1) (lab : α → L) (τ : ℝ) :
    graph (fun a x => c a * v a x) lab τ = graph v lab τ := by
  simp only [graph, active_phase v c hc, norm_plain_phase v c hc]

end SarnakK.Overlap
