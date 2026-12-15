module

public import SarnakK.OverlapGeometry
public import SarnakK.OverlapEnergy

/-!
# The finite overlap graph after opening the prime sum

A vertex here records both a centre and a prime label. The graph is
ordered. Its edge condition uses the unweighted overlap. Keep the cost
of deleting the old mark, the repeated labels, and the number of
nonvanishing overlaps separate. This allows a geometric overlap bound
instead of paying for the square of the entire vertex count.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators ComplexConjugate

variable {α X L : Type} [Fintype α] [Fintype X]
    (v : α → X → ℂ) (lab : α → L)

def plain (e : α × α) := ∑ x, v e.1 x * conj (v e.2 x)

def weighted (ν : X → ℝ) (e : α × α) :=
  ∑ x, (ν x : ℂ) * (v e.1 x * conj (v e.2 x))

def active : Finset (α × α) :=
  Finset.univ.filter fun e => ∃ x, v e.1 x ≠ 0 ∧ v e.2 x ≠ 0

def graph (τ : ℝ) : Finset (α × α) :=
  (active v).filter fun e => lab e.1 ≠ lab e.2 ∧ τ ≤ ‖plain v e‖

def repeated : ℝ :=
  ∑ e ∈ active v, if lab e.1 = lab e.2 then ‖plain v e‖ else 0

theorem symmetric {τ : ℝ} {a b : α} (h : (a,b) ∈ graph v lab τ) :
    (b,a) ∈ graph v lab τ := by
  obtain ⟨ha, hn, ht⟩ := Finset.mem_filter.mp h
  obtain ⟨x,hx,hy⟩ := (Finset.mem_filter.mp ha).2
  have hp : plain v (b,a) = conj (plain v (a,b)) := by
    simp only [plain, map_sum, map_mul, starRingEnd_self_apply, mul_comm]
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x, hy, hx⟩, Ne.symm hn, ?_⟩
  rw [hp, Complex.norm_conj]
  exact ht

/-- A lower bound on the opened sum gives a lower bound on the edge
count after subtracting the three explicitly displayed costs. -/
theorem edge_bound (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x)
    (hu : ∀ x, ‖u x‖ ≤ 1) {τ M : ℝ} (hτ : 0 ≤ τ)
    (hM : ∀ e ∈ graph v lab τ, ‖plain v e‖ ≤ M) :
    ‖∑ x, (ν x : ℂ) * u x * (∑ a, v a x)‖ ^ 2 ≤ (∑ x, ν x) *
      ((∑ e ∈ active v, ‖weighted v ν e - plain v e‖) + repeated v lab +
        (active v).card * τ + (graph v lab τ).card * M) := by
  apply (overlap_energy ν u v hν hu).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => hν i)
  have hs : (∑ a, ∑ b, ‖weighted v ν (a,b)‖) =
      ∑ e ∈ active v, ‖weighted v ν e‖ := by
    rw [← Fintype.sum_prod_type (fun e : α × α => ‖weighted v ν e‖)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    suffices weighted v ν e = 0 by rw [this, norm_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_cases ha : v e.1 x = 0
    · simp [ha]
    have hb : v e.2 x = 0 := by
      by_contra h
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ha, h⟩)
    simp [hb]
  refine hs.trans_le ?_
  have hn : (graph v lab τ).card * M =
      ∑ e ∈ active v, if lab e.1 ≠ lab e.2 ∧ τ ≤ ‖plain v e‖ then M else 0 := by
    unfold graph
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have ht : (active v).card * τ = ∑ _e ∈ active v, τ := by
    rw [Finset.sum_const, nsmul_eq_mul]
  unfold repeated
  rw [hn, ht, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have h := norm_add_le (weighted v ν e - plain v e) (plain v e)
  rw [sub_add_cancel] at h
  by_cases eq : lab e.1 = lab e.2
  · simp only [eq, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    linarith only [h,hτ]
  by_cases hb : τ ≤ ‖plain v e‖
  · rw [ite_eq_right eq, ite_eq_left (And.intro eq hb)]
    linarith only [h,hτ,hM e (Finset.mem_filter.mpr ⟨he,eq,hb⟩)]
  · have hn' : ¬ (lab e.1 ≠ lab e.2 ∧ τ ≤ ‖plain v e‖) := fun h' => hb h'.2
    rw [ite_eq_right eq, ite_eq_right hn']
    linarith only [h,not_le.mp hb]

variable {K : Type} [Field K] [NumberField K]

/-- The first vertex uses q and the second uses p. The arithmetic
obstruction is therefore p z₁ − q z₂. -/
theorem edge_geometry (p z : α → 𝓞 K) (m : X → 𝓞 K) {Q h τ : ℝ}
    (hp : ∀ a, ∀ φ : K →+* ℂ, ‖φ (p a : K)‖ ≤ Q)
    (hz : ∀ a, ∀ φ : K →+* ℂ, 2 * Q * h < ‖φ (z a : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((p a * m x : 𝓞 K) : K) - φ (z a : K)‖ ≤ h)
    {a b : α} (he : (a,b) ∈ graph v p τ) :
    z a ≠ z b ∧ p a ≠ p b ∧ τ ≤ ‖plain v (a,b)‖ ∧
    ∀ φ : K →+* ℂ,
      ‖φ ((p b * z a : 𝓞 K) : K) - φ ((p a * z b : 𝓞 K) : K)‖ ≤ 2 * Q * h := by
  obtain ⟨ha,hne,ht⟩ := Finset.mem_filter.mp he
  obtain ⟨x,hx,hy⟩ := (Finset.mem_filter.mp ha).2
  have hc := overlap_geometry (hp b) (hp a) (hs a x hx) (hs b x hy)
  exact ⟨overlap_no_loop (Ne.symm hne) (hz a) hc,hne,ht,hc⟩

end SarnakK.Overlap
