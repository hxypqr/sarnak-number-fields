module

public import SarnakK.CitedInputs

/-!
# Disintegrated prime rows

A sample records time and any remaining randomness over the finite residue
space. A word may be chosen separately over every residue. The same sample
is used for all shifted sites, for every complexity, and for the fit.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology PrimeClasses
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {k : ℕ}

abbrev RowFrame.Period (B : RowFrame e k) (n : ℕ) :=
  𝓞 K ⧸ (⨅ i, principalRow (B.T n) i)

structure RowSample (B : RowFrame e k) (n : ℕ) where
  pick : B.Period n → B.J n
  F : B.Period n → 𝓞 K → ℝ
  u : 𝓞 K → ℂ
  V : B.Period n → ↥(B.T n) → ↥(cube e (B.P n)) → 𝓞 K → ℝ

namespace RowSample
variable {B : RowFrame e k} {n : ℕ} (d : RowSample B n)

def mark (B : RowFrame e k) (n : ℕ) (z : B.Period n) (i : ↥(B.T n))
    (x : ↥(cube e (B.P n))) : ℝ :=
  if Quotient.out z + x.val ∈ principalRow (B.T n) i then
    (Ideal.absNorm (principalRow (B.T n) i) : ℝ) else 0

def value (s : Finset (𝓞 K)) : ℂ :=
  letI := B.qall n
  𝔼 z : B.Period n, 𝔼 i : ↥(B.T n), 𝔼 x : ↥(cube e (B.P n)),
    (mark B n z i x : ℂ) * (d.u i.val * ∏ t ∈ s, (d.V z i x t : ℂ))

def gap (s : Finset (𝓞 K)) (j : 𝓞 K) : ℝ :=
  letI := B.qall n
  𝔼 z : B.Period n, 𝔼 i : ↥(B.T n), 𝔼 x : ↥(cube e (B.P n)),
    mark B n z i x * ∑ t ∈ s,
      |d.V z i x t - B.f n (d.pick z) (x.val + (t - j) * i.val)|

def fit : ℝ :=
  letI := B.qall n
  𝔼 z : B.Period n, 𝔼 x ∈ cube e (B.P n), wordMark (principalRow (B.T n)) z x *
    (B.f n (d.pick z) x + d.F z x) ^ 2

def score (ψ : B.J n → 𝓞 K → ℂ) : ℝ :=
  letI := B.qall n
  𝔼 z : B.Period n, ‖𝔼 x ∈ cube e (B.P n),
    (wordMark (principalRow (B.T n)) z x : ℂ) *
      ((d.F z x : ℂ) * ψ (d.pick z) x)‖

theorem fit_nonneg : 0 ≤ d.fit := by
  let _ := B.qall n
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    mul_nonneg (wordMark_nonneg _ _ _) (sq_nonneg _)

theorem gap_nonneg (s : Finset (𝓞 K)) (j : 𝓞 K) : 0 ≤ d.gap s j := by
  let _ := B.qall n
  refine Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => mul_nonneg ?_
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  unfold mark
  split <;> positivity

/-- Entry zero controls the two errors from prediction. Subsequent
entries control all choices of a test for each dictionary word. -/
structure Good (W : ℕ → Set (ℤ → ℂ)) (s : Finset (𝓞 K)) (j : 𝓞 K)
    (loss : ℕ → ℝ) : Prop where
  amplitude : ∀ y ∈ B.T n, ‖d.u y‖ ≤ 1
  bounded : ∀ z i x t, |d.V z i x t| ≤ 1
  error : d.fit + d.gap s j ≤ loss 0
  upper : ∀ c, ∀ ψ : B.J n → 𝓞 K → ℂ,
    (∀ a, ψ a ∈ pulledTests e W c) → d.score ψ ≤ loss (c + 1)

variable {W : ℕ → Set (ℤ → ℂ)} {s : Finset (𝓞 K)} {j : 𝓞 K}

def assemble (r : ∀ n, RowSample B n) (l : ℕ → ℕ → ℝ)
    (hg : ∀ n, (r n).Good W s j (fun c => l c n))
    (ht : ∀ c, Tendsto (l c) atTop (𝓝 0)) : OrdinaryRows e k W where
  toRowFrame := B
  pick n := (r n).pick
  F n := (r n).F
  u n := (r n).u
  amplitude := Eventually.of_forall fun n => (hg n).amplitude
  fit := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht 0)
    (fun n => (r n).fit_nonneg)
    (fun n => (le_add_of_nonneg_right ((r n).gap_nonneg s j)).trans (hg n).error)
  upper c := by
    refine ⟨l (c+1), ht (c+1), ?_⟩
    intro ψ hψ
    exact hψ.mono fun n hn => (hg n).upper c (ψ n) hn

set_option maxHeartbeats 1500000 in
/-- Given one path of samples, the usual reduction now needs only
one-site estimates along it. The comparison uses the original values
of the product, before any site is replaced. -/
theorem path_limit {B : RowFrame e s.card}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : 2 ≤ s.card) (hj : j ∈ s) (hsum : LogPrimeAsymptotic B.T B.P)
    (hvol : PrimeClasses.KaiVolumeInput K
      (translateWindow (fun R => cube e (B.side R + 1)) B.offset) s.card)
    (r : ∀ n, RowSample B n) (l : ℕ → ℕ → ℝ)
    (hg : ∀ n, (r n).Good W s j (fun c => l c n))
    (ht : ∀ c, Tendsto (l c) atTop (𝓝 0)) :
    Tendsto (fun n => (r n).value s) atTop (𝓝 0) := by
  let D := assemble r l hg ht
  let hcount := D.count hsum
  let hinv := hi (D.m+2) (by omega)
  let M := D.toRecord hcount hinv
  let V : M.Values (𝓞 K) := fun n => (r n).V
  have hgap : Tendsto (fun n => (r n).gap s j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht 0)
      (fun n => (r n).gap_nonneg s j)
      (fun n => (le_add_of_nonneg_left (r n).fit_nonneg).trans (hg n).error)
  exact PrimeRecord.exterior_limit s hs j hj (fun i => i - j) (sub_self j)
    (fun _ _ _ _ heq => sub_left_inj.mp heq) M (D.forms_of_volume hcount hinv hvol)
    V (Eventually.of_forall fun n => (hg n).bounded) hgap

end RowSample
end SarnakK
