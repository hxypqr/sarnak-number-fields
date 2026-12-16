module

public import SarnakK.MarkWaveAtom

/-!
# Weighted comparison on residue slices

The local lifting problem concerns one atom at a time. Its target is
a global word of cost one. Each local error is charged in the raw
pairing. The mixture of global competitors is weighted by the actual
slice cardinalities, so it still has cost one.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {D V : Type} [Fintype V] {R : D → Type} [∀ d, Fintype (R d)]
    (q : ∀ d, V → R d)

def fraction (d : D) (r : R d) := (Fintype.card (Slice q d r):ℝ) / Fintype.card V

omit [∀ d, Fintype (R d)] in
theorem fraction_nonneg (d : D) (r : R d) : 0 ≤ fraction q d r :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem slice_score (d : D) (f Z : V → ℂ) :
    ∑ r, score (sliceWord q d r f) (sliceWord q d r Z) = score f Z :=
  Fintype.sum_fiberwise (q d) (fun v => dot (f v) (Z v))

theorem slice_card (d : D) :
    ∑ r, (Fintype.card (Slice q d r) : ℝ) = Fintype.card V := by
  have h := Fintype.sum_fiberwise (q d) (fun _ => (1:ℝ))
  simpa [Slice] using h

theorem fraction_sum [Nonempty V] (d : D) : ∑ r, fraction q d r = 1 := by
  rw [show (∑ r, fraction q d r) = _ from
    (Finset.sum_div _ _ _).symm,slice_card,div_self (by positivity)]

variable {q} {B : Set (V → ℂ)} {U : ∀ d r, Set (Slice q d r → ℂ)} {Z : V → ℂ}

/-- Compare one local atom with a global competitor. -/
def Lift (q : ∀ d, V → R d) (U : ∀ d r, Set (Slice q d r → ℂ)) (B : Set (V → ℂ))
    (Z : V → ℂ) (E : ∀ d, R d → ℝ) : Prop :=
  ∀ d r, ∀ f ∈ U d r, ∃ a, WaveCost B 1 a ∧
    |score f (sliceWord q d r Z)| ≤ fraction q d r * score a Z + E d r

variable {E : ∀ d, R d → ℝ}

omit [∀ d, Fintype (R d)] in
theorem Lift.slice (h : Lift q U B Z E) (hE : ∀ d r, 0 ≤ E d r) (d : D) (r : R d)
    {f : Slice q d r → ℂ} (hf : WaveCost (U d r) 1 f) :
    ∃ a, WaveCost B 1 a ∧
      score f (sliceWord q d r Z) ≤ fraction q d r * score a Z + E d r := by
  obtain ⟨u,hu,he⟩ := single hf (sliceWord q d r Z)
  have hb := (le_abs_self _).trans he
  rcases Set.mem_insert_iff.mp hu with h₀|hm
  · refine ⟨0,.increase zero_le_one .zero,hb.trans ?_⟩
    rw [h₀,score_zero,abs_zero,score_zero,mul_zero,zero_add]
    exact hE d r
  · obtain ⟨a,ha,ht⟩ := h d r u hm
    exact ⟨a,ha,hb.trans ht⟩

theorem Lift.direction [Nonempty V] (h : Lift q U B Z E) (hE : ∀ d r, 0 ≤ E d r)
    (d : D) (f : V → ℂ) (hf : ∀ r, WaveCost (U d r) 1 (sliceWord q d r f)) :
    ∃ a, WaveCost B 1 a ∧ score f Z ≤ score a Z + ∑ r, E d r := by
  choose a ha he using fun r => h.slice hE d r (hf r)
  have hc := WaveCost.weighted Finset.univ (fraction q d) a
    (fun _ _ => fraction_nonneg _ _ _) (fun r _ => ha r)
  rw [fraction_sum,one_mul] at hc
  refine ⟨_,hc,?_⟩
  rw [score_weighted,← Finset.sum_add_distrib,← slice_score q d f Z]
  exact Finset.sum_le_sum fun r _ => he r

variable [Fintype D]

theorem Lift.average [Nonempty V] (h : Lift q U B Z E) (hE : ∀ d r, 0 ≤ E d r)
    (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    (f : D → V → ℂ) (hf : ∀ d r, WaveCost (U d r) 1 (sliceWord q d r (f d))) :
    ∃ a, WaveCost B 1 a ∧
      score (∑ d, p d • f d) Z ≤ score a Z + ∑ d, p d * ∑ r, E d r := by
  choose a ha he using fun d => h.direction hE d (f d) (hf d)
  have hc := WaveCost.weighted Finset.univ p a (fun d _ => hp d) (fun d _ => ha d)
  rw [hs,one_mul] at hc
  refine ⟨_,hc,?_⟩
  rw [score_weighted,score_weighted,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he d) (hp d)

end SarnakK.PrimeTransfer.MarkWave
