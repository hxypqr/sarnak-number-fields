module

public import SarnakK.OverlapFibre
public import SarnakK.OverlapPhases

/-!
# From large opened sums to many labelled overlaps

The estimate is finite and retains the error in deleting the arithmetic
mark. In the application each row is a centre and the columns index
prime elements. The graph uses the coarser label of the prime below.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical BigOperators

variable {I J X L R : Type} [Fintype I] [Fintype J] [Fintype X] [DecidableEq R]
    {v : I × J → X → ℂ} {p : I × J → L} {P : Finset L} {D : ℕ}

theorem opened_energy (ht : UniqueTargets v p) (hp : ∀ a, p a ∈ P)
    (l : L → R) (hf : ∀ q ∈ P, (P.filter fun r => l r = l q).card ≤ D)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1)
    {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M) :
    (∑ i, ‖∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)‖) ^ 2 ≤ (∑ x, ν x) *
      ((∑ e ∈ active v, ‖weighted v ν e - plain v e‖) + ((Fintype.card (I × J) : ℝ) * D) * M +
        ((Fintype.card (I × J) : ℝ) * P.card) * τ + (graph v (l ∘ p) τ).card * M) := by
  obtain ⟨c,hc,halign⟩ := align_phases v ν u
  let w : I × J → ℂ := fun a => c a.1
  have hw (a : I × J) : ‖w a‖ = 1 := hc a.1
  have ht' : UniqueTargets (fun a x => w a * v a x) p := by
    unfold UniqueTargets
    rw [active_phase v w hw]
    exact ht
  have hb : ∀ e ∈ active (fun a x => w a * v a x),
      ‖plain (fun a x => w a * v a x) e‖ ≤ M := by
    rw [active_phase v w hw]
    intro e he
    rw [norm_plain_phase v w hw]
    exact hbound e he
  have h := fibre_energy ht' hp l hf ν u hν hu hτ hM hb
  rw [halign]
  simp only [active_phase v w hw, graph_phase v w hw, norm_error_phase v w hw] at h
  exact h

/-- All tests need only be large in modulus. B is a requested real
edge threshold and E bounds the sum of the absolute mark errors. -/
theorem many_edges (ht : UniqueTargets v p) (hp : ∀ a, p a ∈ P)
    (l : L → R) (hf : ∀ q ∈ P, (P.filter fun r => l r = l q).card ≤ D)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1)
    {τ M ρ E B : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M)
    (hρ : 0 ≤ ρ) (hrow : ∀ i, ρ ≤ ‖∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)‖)
    (herr : (∑ e ∈ active v, ‖weighted v ν e - plain v e‖) ≤ E)
    (hgap : (∑ x, ν x) * (E + ((Fintype.card (I × J) : ℝ) * D) * M +
      ((Fintype.card (I × J) : ℝ) * P.card) * τ + B * M) < ((Fintype.card I : ℝ) * ρ) ^ 2) :
    B < ((graph v (l ∘ p) τ).card : ℝ) := by
  have hlow : (Fintype.card I : ℝ) * ρ ≤
      ∑ i, ‖∑ x, (ν x : ℂ) * u x * (∑ q, v (i,q) x)‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i))
  by_contra! hsmall
  apply hgap.not_ge
  refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hρ) hlow 2).trans ?_
  refine (opened_energy ht hp l hf ν u hν hu hτ hM hbound).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add herr le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_right hsmall hM)) (Finset.sum_nonneg fun i _ => hν i)

end SarnakK.Overlap
