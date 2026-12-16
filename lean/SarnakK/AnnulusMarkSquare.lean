module

public import SarnakK.AnnulusMoment
public import SarnakK.BoxMarkCounts
public import SarnakK.MarkSquare

/-!
# Mean square control of the marks on an archimedean annulus

For any tolerance, choose a cap on normalized weights and a bound on
the largest pair of norms relative to the observation scale. Both
choices are uniform over the family of primes. Only on the diagonal
does a repeated prime contribute to the main term in the variance.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

private theorem weight_total {P : Finset (𝓞 K)} {a : 𝓞 K → ℝ}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (ha : ∀ p ∈ P, 0 ≤ a p)
    (hn : ∑ p ∈ P, a p / ‖normN p‖ = 1)
    {M : ℝ} (hN : ∀ p ∈ P, ‖normN p‖ ≤ M) :
    ∑ p ∈ P, a p ≤ M := by
  calc
    _ ≤ ∑ p ∈ P, a p / ‖normN p‖ * M := by
      refine Finset.sum_le_sum fun p h => ?_
      have hpos : 0 < ‖normN p‖ := by
        rw [normN, Complex.norm_natCast]
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
          (hp p h).ne_zero))
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact mul_le_mul_of_nonneg_left (hN p h) (ha p h)
    _ = M := by rw [← Finset.sum_mul,hn,one_mul]

private theorem box_weighted_square (e : Coordinates K) (z : 𝓞 K) (N : ℕ)
    {P : Finset (𝓞 K)} {a : 𝓞 K → ℝ} {c M : ℝ} (hM : 1 ≤ M) (hsize : M ^ 2 ≤ N)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hN : ∀ p ∈ P, ‖normN p‖ ≤ M)
    (ha : ∀ p ∈ P, 0 ≤ a p) (hc : ∀ p ∈ P, a p ≤ c)
    (hn : ∑ p ∈ P, a p / ‖normN p‖ = 1) :
    (∑ n ∈ (cube e N).image (fun i => z+i), ‖weightedMark P a n - 1‖ ^ 2) ≤
      (N : ℝ) ^ dK * c + boxMarkError K N * (3 * M ^ 2) := by
  let B := (cube e N).image (fun i => z+i)
  have hinj : Function.Injective (fun i : 𝓞 K => z + i) := fun _ _ h => add_left_cancel h
  have hcard : (B.card : ℝ) = (N : ℝ) ^ dK := by
    unfold B
    rw [Finset.card_image_of_injective _ hinj,card_cube,Nat.cast_pow]
  have hM' : M ≤ M ^ 2 := by nlinarith
  have hs (p : 𝓞 K) (h : p ∈ P) := box_mark_count e z N (hp p h)
    ((hN p h).trans (hM'.trans hsize))
  have he := boxMarkError_nonneg K N
  have hcc (p : 𝓞 K) (h : p ∈ P) : a p ≤ (c⁻¹)⁻¹ := (hc p h).trans_eq (inv_inv c).symm
  have hw := weightedMark_square B P a (m := c⁻¹) he ha hcc hn
    (fun p h => (hs p h).1) (fun p h => (hs p h).2)
    (fun p h q hq hne => box_mark_pair e z N (hp p h) (hp q hq)
      (fun heq => hne (hi h hq heq))
      ((mul_le_mul (hN p h) (hN q hq) (norm_nonneg _) (zero_le_one.trans hM)).trans
        (by rw [← sq]; exact hsize)))
  rw [hcard,inv_inv] at hw
  refine hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ he))
  have htot := weight_total hp ha hn hN
  have htot' := pow_le_pow_left₀ (Finset.sum_nonneg ha) htot 2
  linarith

theorem annulus_mark_square (e : Coordinates K) {L ε : ℝ} (hL : 1 < L) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ {M : ℝ}, 1 ≤ M → M ^ 2 ≤ c * X →
      ∀ (P : Finset (𝓞 K)) (a : 𝓞 K → ℝ), (∀ p ∈ P, Prime (Ideal.span {p})) →
      Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P →
      (∀ p ∈ P, ‖normN p‖ ≤ M) → (∀ p ∈ P, 0 ≤ a p) → (∀ p ∈ P, a p ≤ c) →
      (∑ p ∈ P, a p / ‖normN p‖ = 1) →
      harmonicMoment (annulus K L X) (fun n => weightedMark P a n - 1) ≤ ε ^ 2 := by
  obtain ⟨B,hB,hbox⟩ := outer_mark_box e hL
  have hL' := zero_lt_one.trans hL
  let D := (dK : ℝ) * 2 ^ (dK-1)
  have hD : 0 ≤ D := by unfold D; positivity
  let A := (B * L) ^ dK
  have hA : 0 < A := by unfold A; positivity
  let c := min 1 (ε ^ 2 / (A * (1 + 3 * D)))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc' : c * (A * (1 + 3 * D)) ≤ ε ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < A * (1 + 3 * D))).mp (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  filter_upwards [hbox,eventually_gt_atTop (0 : ℝ)] with X hb hX
  intro M hM hcut P a hp hi hN ha hac hn
  obtain ⟨z,N,hlo,hhi,hs⟩ := hb
  have hsize : M ^ 2 ≤ N :=
    hcut.trans ((mul_le_of_le_one_left hX.le hc1).trans hlo)
  have hw := box_weighted_square e z N hM hsize hp hi hN ha hac hn
  refine (harmonicMoment_box e hL' hX hs _).trans
    ((div_le_div_of_nonneg_right hw (by positivity)).trans ?_)
  have hcost := moment_box_cost (Module.finrank_pos : 0 < dK) hL' hX
    (inv_nonneg.mpr hc.le) (show 0 ≤ 3 * M ^ 2 by positivity) hlo hhi
  rw [inv_inv] at hcost
  refine hcost.trans ?_
  change A * (c + D * (3 * M ^ 2) / X) ≤ ε ^ 2
  have hu : D * (3 * M ^ 2) / X ≤ 3 * D * c := by
    rw [div_le_iff₀ hX]
    calc
      _ ≤ D * (3 * (c * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut (by norm_num)) hD
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hA.le).trans
    ((show A * (c + 3 * D * c) = c * (A * (1 + 3 * D)) by ring).trans_le hc')

end SarnakK.PrimeTransfer
