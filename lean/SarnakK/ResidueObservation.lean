module

public import SarnakK.CommonObservation

/-!
# The simultaneous observation for actual divisibility marks

The residue function r i v is the residue class required of a start
for row i to hit site v. A uniform residue alphabet has size N(i).
Only deterministic counts enter the conclusion. In particular two
different rows may lie above the same rational prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped BigOperators Classical

variable {I V J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype V] [Nonempty V] [Fintype J] [Nonempty J]
  {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

def residueHit (r : ∀ i, V → Z i) (i : I) (x : Z i) (v : V) : ℝ :=
  if x = r i v then Fintype.card (Z i) else 0

omit [Fintype I] [Nonempty I] [DecidableEq I] [Fintype V] [Nonempty V] in
theorem residueHit_mean (r : ∀ i, V → Z i) (i : I) (v : V) :
    (𝔼 x, residueHit r i x v) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  have h : (Fintype.card (Z i) : ℝ) ≠ 0 := by positivity
  simp [residueHit, h]

private theorem cap_by_count (W a : V → ℝ) (p : V → Prop) [DecidablePred p]
    {B L H : ℝ} (hW : ∀ v, 0 ≤ W v) (hw : ∀ v, W v ≤ B) (hL : 0 ≤ L)
    (ha : ∀ v, p v → a v ≤ L) (hz : ∀ v, ¬p v → a v = 0)
    (hn : ((Finset.univ.filter p).card : ℝ) ≤ H) :
    sites W a ≤ B * L * H / Fintype.card V := by
  have hB : 0 ≤ B := (hW (Classical.arbitrary V)).trans (hw _)
  rw [sites, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_subset (Finset.filter_subset p Finset.univ)
    (fun v hv hnot => by rw [hz v (fun hp => hnot (Finset.mem_filter.mpr ⟨hv, hp⟩)), mul_zero])]
  refine (Finset.sum_le_sum (fun v hv =>
    (mul_le_mul_of_nonneg_left (ha v (Finset.mem_filter.mp hv).2) (hW v)).trans
      (mul_le_mul_of_nonneg_right (hw v) hL))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hn (mul_nonneg hB hL)

/-- Deterministic hypotheses are a bound on W, a maximum residue
alphabet size, a maximum row length and at most one common site per
pair of rows. No stochastic bias or exceptional-set bound is assumed. -/
theorem common_residue_observation (W : V → ℝ) (r : ∀ i, V → Z i)
    (A : J → V → I → ℝ) (pick : (∀ i, Z i) → J)
    (fitted : (∀ i, Z i) → V → I → ℝ) (Y : (∀ i, Z i) → V → ℝ)
    {B L H C b t : ℝ} (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hb : 0 < b) (ht : 0 < t)
    (ht' : t * (16 * (4*C) / Fintype.card I) ≤ 1/2)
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
      ((Real.log (2 * Fintype.card J) + Fintype.card I *
        (t * (16 * (4*C) / Fintype.card I))^2) / t +
       2 * (4 * (Fintype.card I * b) + 4 * (4*C)) * (Fintype.card I * Real.exp (-C / b))) +
      2 * ((Real.log (2 * Fintype.card J) + Fintype.card I *
        (t * (8 * C / Fintype.card I))^2) / t) := by
  have hk (i : I) (x : Z i) (v : V) : 0 ≤ residueHit r i x v := by
    unfold residueHit
    split <;> positivity
  have hl (i : I) (x : Z i) (v : V) : residueHit r i x v ≤ L := by
    unfold residueHit
    split
    · exact hsize i
    · exact hL
  refine common_observation W (residueHit r) A pick fitted Y hC hb ht ht' hW hk
    (residueHit_mean r) hA ?_ ?_ ?_
  · intro i x
    exact (cap_by_count W _ (fun v => x = r i v) hW hw hL (fun v _ => hl i x v)
      (fun _ hv => ite_eq_right hv) (hlen i x)).trans hs
  · intro i j hij x y
    have hn : ((Finset.univ.filter (fun v => x = r i v ∧ y = r j v)).card : ℝ) ≤ 1 := by
      exact_mod_cast hoverlap i j hij x y
    refine (cap_by_count W _ (fun v => x = r i v ∧ y = r j v) (H := 1) hW hw (mul_nonneg hL hL)
      (fun v _ => mul_le_mul (hl i x v) (hl j y v) (hk j y v) hL) ?_ hn).trans ?_
    · intro v hv
      by_cases hx : x = r i v
      · have hy : y ≠ r j v := fun h => hv ⟨hx,h⟩
        simp [residueHit, hy]
      · simp [residueHit, hx]
    · simpa only [mul_one] using hp
  · intro z v i hn
    apply hit
    by_contra he
    exact hn (ite_eq_right he)

end SarnakK.RecordFit
