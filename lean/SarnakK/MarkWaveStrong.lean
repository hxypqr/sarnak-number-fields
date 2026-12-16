module

public import SarnakK.MarkWaveMass

/-!
# A positive mass of individual rows sees the residual

The bound for a weak row is inherited by every word of cost one
on that row. This gives the density hypothesis for the detection
argument without having to enumerate the wave families.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {D V : Type} [Fintype V] {R : D → Type}
    {q : ∀ d, V → R d} {U : ∀ d r, Set (Slice q d r → ℂ)} {F : V → ℂ} {t : ℝ}

def strong (q : ∀ d, V → R d) (U : ∀ d r, Set (Slice q d r → ℂ))
    (F : V → ℂ) (t : ℝ) (d : D) (r : R d) : Prop :=
  ∃ f ∈ U d r, t * size q d r < |score f (sliceWord q d r F)|

theorem row_estimate (ht : 0 ≤ t) (hu : ∀ d r, ∀ f ∈ U d r, unit f)
    (hF : unit F) (d : D) (r : R d) {g : Slice q d r → ℂ}
    (hg : WaveCost (U d r) 1 g) :
    score g (sliceWord q d r F) ≤
        t * size q d r + 1 * marked q (strong q U F t) d r := by
  have hx := mul_nonneg ht (size_nonneg q d r)
  refine (le_abs_self _).trans ?_
  rw [one_mul,marked]
  split
  · have hb : unit (sliceWord q d r F) := fun v => hF v.val
    have he := score_bound (hg.unit_bound (hu d r)) hb
    rw [mul_one] at he
    exact he.trans (le_add_of_nonneg_left hx)
  next h =>
    rw [add_zero]
    obtain ⟨f,hf,hfg⟩ := single hg (sliceWord q d r F)
    refine hfg.trans ?_
    rcases Set.mem_insert_iff.mp hf with h₀|hm
    · rwa [h₀,score_zero,abs_zero]
    · exact le_of_not_gt (fun h' => h ⟨f,hm,h'⟩)

variable [Fintype D] [∀ d, Fintype (R d)] {p : D → ℝ} {g : D → V → ℂ}

omit [Fintype V] [∀ d, Fintype (R d)] in
theorem direction_unit (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    (hu : ∀ d r, ∀ f ∈ U d r, unit f)
    (hg : ∀ d r, WaveCost (U d r) 1 (sliceWord q d r (g d))) :
    unit (∑ d, p d • g d) := by
  intro v
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans_eq hs)
  intro d _
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp d)]
  exact mul_le_of_le_one_right (hp d)
    ((hg d (q d v)).unit_bound (hu d (q d v)) ⟨v,rfl⟩)

theorem strong_density (ht : 0 ≤ t) (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    (hu : ∀ d r, ∀ f ∈ U d r, unit f)
    (hg : ∀ d r, WaveCost (U d r) 1 (sliceWord q d r (g d)))
    (he : 2*t * Fintype.card V < energy (∑ d, p d • g d)) :
    t * Fintype.card V < total p (marked q (strong q U (∑ d, p d • g d) t)) := by
  let F := ∑ d, p d • g d
  have hF : unit F := direction_unit hp hs hu hg
  let E := fun d r => score (sliceWord q d r (g d)) (sliceWord q d r F)
  have h₀ : energy F = total p E := by
    rw [← score_self,show score F F = _ from score_weighted p g F]
    exact Finset.sum_congr rfl fun d _ => congrArg (p d * ·) (slice_score q d (g d) F).symm
  have h₁ := total_estimate (E := E) q hp hs
    (fun d r => row_estimate ht hu hF d r (hg d r))
  change 2*t * Fintype.card V < energy F at he
  rw [← h₀,one_mul] at h₁
  linarith only [he,h₁]

end SarnakK.PrimeTransfer.MarkWave
