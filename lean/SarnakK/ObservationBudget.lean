module

public import SarnakK.ResidueObservation

/-!
# A cardinality budget for deleting top-prime marks

The deterministic tolerance ε is at least the square root of
log(2 times the number of records) divided by the number of primes,
with the division inside the square root. The concentration loss
is at most 384 C ε plus the explicitly displayed exceptional error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped BigOperators Classical

variable {I V J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]
  {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

theorem observation_budget (W : V → ℝ) (r : ∀ i, V → Z i)
    (A : J → V → I → ℝ) (pick : (∀ i, Z i) → J)
    (fitted : (∀ i, Z i) → V → I → ℝ) (Y : (∀ i, Z i) → V → ℝ)
    {B L H C b ε : ℝ} (hL : 0 ≤ L)
    (hC : 0 < C) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hlog : Real.log (2 * Fintype.card J) ≤ Fintype.card I * ε^2)
    (hW : ∀ v, 0 ≤ W v) (hw : ∀ v, W v ≤ B)
    (hA : ∀ j v i, |A j v i| ≤ 1)
    (hsize : ∀ i, (Fintype.card (Z i) : ℝ) ≤ L)
    (hlen : ∀ i (x : Z i), ((Finset.univ.filter (fun v => x = r i v)).card : ℝ) ≤ H)
    (hoverlap : ∀ i j, i ≠ j → ∀ (x : Z i) (y : Z j),
      (Finset.univ.filter (fun v => x = r i v ∧ y = r j v)).card ≤ 1)
    (hs : B * L * H / Fintype.card V ≤ C)
    (hp : B * (L * L) / Fintype.card V ≤ Fintype.card I * b)
    (hit : ∀ (z : ∀ i, Z i) v i, z i = r i v → A (pick z) v i = fitted z v i) :
    let k := markVector (residueHit r)
    (𝔼 z, sites W (fun v => fit (k z v) (fun _ => common (A (pick z) v)) (Y z v))) ≤
      4 * (𝔼 z, sites W (fun v => doubleFit (k z v) (fitted z v) (Y z v))) +
      2 * (𝔼 z, sites W (fun v => fit (k z v) (fitted z v) (Y z v))) +
      384 * C * ε +
      2 * (4 * (Fintype.card I * b) + 4 * (4*C)) * (Fintype.card I * Real.exp (-C / b)) := by
  let M := (Fintype.card I : ℝ)
  have hM : 0 < M := by unfold M; positivity
  let t := M * ε / (64 * C)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (16 * (4*C) / Fintype.card I) = ε := by
    change t * (16 * (4*C) / M) = ε
    unfold t
    field_simp
    <;> ring
  have hu : t * (8 * C / Fintype.card I) = ε / 8 := by
    change t * (8 * C / M) = ε / 8
    unfold t
    field_simp
    <;> ring
  have hx : (Real.log (2 * Fintype.card J) + M * ε^2) / t ≤ 128 * C * ε := by
    rw [div_le_iff₀ ht]
    refine le_trans (add_le_add hlog le_rfl) ?_
    change M * ε^2 + M * ε^2 ≤ 128 * C * ε * t
    unfold t
    exact le_of_eq (by field_simp; ring)
  have hy : (Real.log (2 * Fintype.card J) + M * (ε/8)^2) / t ≤ 128 * C * ε := by
    refine (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ hM.le)) ht.le).trans hx
    nlinarith only [sq_nonneg ε]
  refine (common_residue_observation W r A pick fitted Y hL hC.le hb ht
    (ht'.le.trans he') hW hw hA hsize hlen hoverlap hs hp hit).trans ?_
  rw [ht', hu]
  unfold M at hx hy
  linarith only [hx, hy]

end SarnakK.RecordFit
