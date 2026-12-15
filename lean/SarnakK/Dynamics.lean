module

public import SarnakK.Products

/-!
# Sliding and uniform disjointness

Adapted from Norm90732 with Codex, proof/SarnakBlocks.lean, Apache-2.0.
The block can be any finite subset of an additive group. The exceptional
threshold is chosen after the net is fixed and before the initial point
is introduced. No restriction of the action to a cyclic subgroup is used.
-/

@[expose] public section

namespace SarnakK
open Filter Topology
open scoped Classical

variable {G : Type} [AddCommGroup G] {X : Type} [MetricSpace X]

/-- An action of the discrete additive group, written with the time first. -/
structure IsContinuousAction (T : G → X → X) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ i n x, T (i + n) x = T i (T n x)
  continuous : ∀ n, Continuous (T n)

/-- Spanning-set definition of entropy zero along Q. The same representative
works for every coordinate in the block. -/
def ZeroEntropy (Q : ℕ → Finset G) (T : G → X → X) : Prop :=
  ∀ δ d : ℝ, 0 < δ → 0 < d → ∀ᶠ H : ℕ in atTop, ∃ C : Finset X,
    (C.card : ℝ) ≤ Real.exp (d * (Q H).card) ∧
    ∀ y : X, ∃ z ∈ C, ∀ i ∈ Q H, dist (T i y) (T i z) < δ

/-- Volume and boundary estimates. Neither requires positive density. -/
structure RegularWindows (A : ℝ → Finset G) (W : ℝ → ℝ) : Prop where
  pos : ∀ᶠ R in atTop, 0 < W R
  mass : ∃ L : ℝ, 0 < L ∧ ∀ᶠ R in atTop, ((A R).card : ℝ) ≤ L * W R
  shift : ∀ i : G, ∀ δ : ℝ, 0 < δ → ∀ᶠ R in atTop, ∀ u : G → ℝ, (∀ n, |u n| ≤ 1) →
    |(∑ n ∈ A R, u (n+i)) - ∑ n ∈ A R, u n| ≤ δ * W R

variable {A : ℝ → Finset G} {W : ℝ → ℝ} {a : G → ℝ}
  {Q : ℕ → Finset G} {T : G → X → X}

lemma RegularWindows.slide (reg : RegularWindows A W) (B : Finset G)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ u : G → ℝ, (∀ n, |u n| ≤ 1) →
      (B.card : ℝ) * |∑ n ∈ A R, u n| ≤
        (∑ n ∈ A R, |∑ i ∈ B, u (n+i)|) + ε * W R * B.card := by
  have h : ∀ᶠ R in atTop, ∀ i ∈ B, ∀ u : G → ℝ, (∀ n, |u n| ≤ 1) →
      |(∑ n ∈ A R, u (n+i)) - ∑ n ∈ A R, u n| ≤ ε * W R :=
    (eventually_all_finset B).mpr fun i _ => reg.shift i ε he
  filter_upwards [h] with R hR
  intro u hu
  let S := ∑ n ∈ A R, u n
  let J := ∑ n ∈ A R, ∑ i ∈ B, u (n+i)
  have heq : J - (B.card : ℝ) * S =
      ∑ i ∈ B, ((∑ n ∈ A R, u (n+i)) - S) := by
    unfold J
    rw [Finset.sum_comm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have herr : |J - (B.card : ℝ) * S| ≤ ε * W R * B.card := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ B, ε * W R := Finset.sum_le_sum fun i hi => hR i hi u hu
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    (B.card : ℝ) * |S| = |J - (J - (B.card : ℝ) * S)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ B.card by positivity)]
    _ ≤ |J| + |J - (B.card : ℝ) * S| := abs_sub _ _
    _ ≤ _ := add_le_add (Finset.abs_sum_le_sum_abs _ _) herr

lemma block_approx (hT : IsContinuousAction T) (ha : ∀ n, |a n| ≤ 1)
    (B : Finset G) (g : X → ℝ) (x z : X) (n : G) (ε : ℝ)
    (hc : ∀ i ∈ B, |g (T i (T n x)) - g (T i z)| ≤ ε) :
    |∑ i ∈ B, a (n+i) * g (T (n+i) x)| ≤
    |∑ i ∈ B, a (n+i) * g (T i z)| + ε * B.card := by
  let u (i : G) := a (n+i) * g (T (n+i) x)
  let v (i : G) := a (n+i) * g (T i z)
  have herr : |(∑ i ∈ B, u i) - ∑ i ∈ B, v i| ≤ ε * B.card := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ B, ε := by
        refine Finset.sum_le_sum fun i hi => ?_
        dsimp only [u, v]
        rw [← mul_sub, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans ?_
        rw [add_comm n i, hT.add]
        exact hc i hi
      _ = ε * B.card := by simp [mul_comm]
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans herr)

omit [AddCommGroup G] [MetricSpace X] in
lemma charge_cover (C : Finset X) (F B : Finset G) (ε d V : ℝ)
    (he : 0 < ε) (hV : 0 < V) (hc : (C.card : ℝ) ≤ Real.exp (d * B.card))
    (v : G → ℝ) (s : X → G → ℝ)
    (hs : ∀ z ∈ C, ∑ n ∈ F, max 0 (s z n - ε * B.card) ≤
      ε * V * B.card / Real.exp (d * B.card))
    (hv : ∀ n, ∃ z ∈ C, v n ≤ s z n + ε * B.card) :
    ∑ n ∈ F, v n ≤ 2 * ε * F.card * B.card + ε * V * B.card := by
  let r (z : X) (n : G) := max 0 (s z n - ε * B.card)
  have htotal : (∑ n ∈ F, ∑ z ∈ C, r z n) ≤ ε * V * B.card := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _z ∈ C, ε * V * B.card / Real.exp (d * B.card) := Finset.sum_le_sum hs
      _ = (C.card : ℝ) * (ε * V * B.card / Real.exp (d * B.card)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (d * B.card) * (ε * V * B.card / Real.exp (d * B.card)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ε * V * B.card := by rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  calc
    _ ≤ ∑ n ∈ F, (2 * ε * B.card + ∑ z ∈ C, r z n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      obtain ⟨z, hz, hz'⟩ := hv n
      have hle : s z n - ε * B.card ≤ ∑ j ∈ C, r j n :=
        (le_max_right 0 _).trans (Finset.single_le_sum
          (f := fun j => r j n) (fun j _ => le_max_left _ _) hz)
      linarith only [hz', hle]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith only [htotal]

/-- Uniformity in x is essential. The quantifier over x follows the
eventual quantifier over R, even when the maximizing point varies. -/
theorem bounded_real [CompactSpace X]
    (reg : RegularWindows A W) (ha : ∀ n, |a n| ≤ 1) (hc : EvenCorrelations A W a)
    (hQ : Tendsto (fun H => (Q H).card) atTop atTop)
    (hT : IsContinuousAction T) (ht : ZeroEntropy Q T)
    (g : X → ℝ) (hg : Continuous g) (hgb : ∀ x, |g x| ≤ 1)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ R in atTop, ∀ x : X, |∑ n ∈ A R, a n * g (T n x)| ≤ η * W R := by
  obtain ⟨L, hL, hm⟩ := reg.mass
  let ε := min 1 (η / (2 * L + 2))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have hgoal : ε * (2 * L + 2) ≤ η :=
    (le_div_iff₀ (by positivity : 0 < 2 * L + 2)).mp (min_le_right _ _)
  let d := ε ^ 2 / 8
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) ε he
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * L + 1) / (ε * d))
  obtain ⟨H, ⟨C, hC, hnet⟩, hsize⟩ :=
    ((ht δ d hδ hd).and (hQ.eventually (eventually_ge_atTop (max M 1)))).exists
  let B := Q H
  have hp : (0 : ℝ) < B.card := by
    exact_mod_cast (show 0 < B.card from (le_max_right M 1).trans hsize)
  have hbig : (2 * L + 1) / (ε * d) < (B.card : ℝ) :=
    hM.trans_le (by exact_mod_cast (le_max_left M 1).trans hsize)
  have hcoef : 2 * L + 1 ≤ ε * Real.exp (d * B.card) := by
    calc
      _ ≤ ε * (d * B.card) := by
        rw [← mul_assoc, mul_comm (ε * d)]
        exact ((div_lt_iff₀ (mul_pos he hd)).mp hbig).le
      _ ≤ ε * Real.exp (d * B.card) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (d * B.card)]) he.le
  let s (z : X) (n : G) := |∑ i ∈ B, a (n+i) * g (T i z)|
  have hs : ∀ᶠ R in atTop, ∀ z ∈ C,
      ∑ n ∈ A R, max 0 (s z n - ε * B.card) ≤
        ε * W R * B.card / Real.exp (d * B.card) := by
    apply (eventually_all_finset C).mpr
    exact fun z _ => concentration hc ha reg.pos hm he he' B hcoef
      (fun i => g (T i z)) (fun i => hgb _)
  filter_upwards [reg.pos, hm, reg.slide B he, hs] with R hW hmass hslide hsR
  intro x
  let u (n : G) := a n * g (T n x)
  have hu (n : G) : |u n| ≤ 1 := by
    unfold u
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (hgb _)
  let v (n : G) := |∑ i ∈ B, u (n+i)|
  have hv (n : G) : ∃ z ∈ C, v n ≤ s z n + ε * B.card := by
    obtain ⟨z, hz, hnear⟩ := hnet (T n x)
    refine ⟨z, hz, block_approx hT ha B g x z n ε ?_⟩
    intro i hi
    simpa only [Real.dist_eq] using (hclose (hnear i hi)).le
  have hsum := charge_cover C (A R) B ε d (W R) he hW hC v s hsR hv
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (∑ n ∈ A R, v n) + ε * W R * B.card := hslide u hu
    _ ≤ (2 * ε * (A R).card * B.card + ε * W R * B.card) + ε * W R * B.card :=
      add_le_add hsum le_rfl
    _ ≤ (2 * ε * (L * W R) * B.card + ε * W R * B.card) + ε * W R * B.card := by
      gcongr
    _ = (B.card : ℝ) * (ε * (2 * L + 2) * W R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgoal hW.le) hp.le

end SarnakK
