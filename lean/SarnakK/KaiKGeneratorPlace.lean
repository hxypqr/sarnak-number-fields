module

public import SarnakK.KaiKTypePacking
public import SarnakK.MixedKKaiCutoff

/-!
# Logarithmic coordinates of nonzero integral elements

We partition the possible archimedean absolute values into intervals of
unit logarithmic length. The product formula gives a common bound on
the number of labels, uniformly over the nonzero principal ideals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Generator
open NumberField Filter PrimeTransfer OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {x y : 𝓞 K} {N : ℕ}
local notation "dK" => Module.finrank ℚ K

def slack (N : ℕ) (x : 𝓞 K) (w : InfinitePlace K) : ℝ :=
  2 * Real.log N - Real.log (w (x:K))

def Inside (N : ℕ) (x : 𝓞 K) : Prop := x ≠ 0 ∧ ∀ w, 0 ≤ slack N x w

omit [NumberField K] in
theorem place_pos (w : InfinitePlace K) (hx : x ≠ 0) : 0 < w (x:K) := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_pos_iff.mpr ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx))

theorem inside_box (e : Coordinates K) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ centredBox e N, x ≠ 0 → Inside N x := by
  obtain ⟨B,_,hB⟩ := region_embeddings e (closedBall 0 1) isBounded_closedBall
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hB,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with N h hN h₁ x hx hne
  rw [region_closedBox e zero_le_one (Nat.cast_pos.mpr hN),one_mul] at h
  refine ⟨hne,fun w => sub_nonneg.mpr ?_⟩
  have hh := (h x hx w.embedding).trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  rw [InfinitePlace.norm_embedding_eq,← sq] at hh
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (place_pos w hne) hh

theorem log_product (hx : x ≠ 0) :
    0 ≤ ∑ w : InfinitePlace K, w.mult * Real.log (w (x:K)) := by
  have hn : (Ideal.absNorm (Ideal.span {x}) : ℝ) = (|Algebra.norm ℚ (x : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton,← Algebra.coe_norm_int,← Int.cast_abs,
      Rat.cast_intCast,← Int.natCast_natAbs,Int.cast_natCast]
  have hp : 1 ≤ (Ideal.absNorm (Ideal.span {x}):ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp hx))
  rw [hn,← InfinitePlace.prod_eq_abs_norm] at hp
  have hl := Real.log_nonneg hp
  rw [Real.log_prod (fun w _ => (pow_pos (place_pos w hx) _).ne')] at hl
  simpa only [Real.log_pow] using hl

theorem slack_bound (hx : Inside N x) (w : InfinitePlace K) :
    slack N x w ≤ 2 * dK * Real.log (N:ℝ) := by
  have hs : slack N x w ≤ ∑ v : InfinitePlace K, (v.mult:ℝ) * slack N x v := by
    refine (le_mul_of_one_le_left (hx.2 w)
      (show (1:ℝ) ≤ w.mult by exact_mod_cast (InfinitePlace.mult_pos (w:=w)))).trans ?_
    exact Finset.single_le_sum (f:=fun v : InfinitePlace K => (v.mult:ℝ) * slack N x v)
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) (hx.2 v)) (Finset.mem_univ w)
  unfold slack at hs ⊢
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at hs
  linarith only [hs,log_product hx.1]

def length (K : Type) [Field K] [NumberField K] (N : ℕ) :=
  ⌊2 * Module.finrank ℚ K * Real.log (N:ℝ)⌋₊ + 1

def label (N : ℕ) (x : 𝓞 K) (w : InfinitePlace K) : Fin (length K N) :=
  ⟨⌊slack N x w⌋₊ % length K N,Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem label_val (hx : Inside N x) (w : InfinitePlace K) :
    (label N x w).val = ⌊slack N x w⌋₊ :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.floor_mono (slack_bound hx w)))

theorem compare (hx : Inside N x) (hy : Inside N y) (he : label N x = label N y)
    (w : InfinitePlace K) : Real.log (w (x:K)) ≤ Real.log (w (y:K)) + 1 := by
  have h := congrArg (fun f : InfinitePlace K → Fin (length K N) => (f w).val) he
  rw [label_val hx,label_val hy] at h
  have hs := Nat.lt_floor_add_one (slack N y w)
  rw [← h] at hs
  have h₀ := Nat.floor_le (hx.2 w)
  unfold slack at hs h₀
  linarith only [hs,h₀]

end SarnakK.PrimeClasses.Kai.Vaughan.Generator
