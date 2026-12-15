module

public import Mathlib

/-!
# A robust neighbourhood by dependent random choice

Take m = 1/L as the mass of a single centre. The total mass can be
strictly less than one. For the threshold matrix D, let U z be the
set of x with D(x,z) = 1. We count ordered pairs including the diagonal.
Neither symmetry nor a bound on the size of L beyond the mass cap is
needed for this part of the robust-set argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

def mass (m : ℝ) (S : Finset V) : ℝ := m * S.card

variable [Fintype V]

def common (m : ℝ) (U : V → Finset V) (p : V × V) : ℝ :=
  mass m (Finset.univ.filter fun z => p ∈ U z ×ˢ U z)

def exceptional (m : ℝ) (U : V → Finset V) (v : ℝ) (S : Finset V) : ℝ :=
  m ^ 2 * (((S ×ˢ S).filter fun p => common m U p < v).card : ℝ)

private theorem count_filter {W : Type} (S : Finset W) (P : W → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ p ∈ S, if P p then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem incidence_sum (m : ℝ) (U : V → Finset V) (B : Finset (V × V)) :
    m * (∑ z, m ^ 2 * ((B.filter fun p => p ∈ U z ×ˢ U z).card : ℝ)) =
      m ^ 2 * ∑ p ∈ B, common m U p := by
  simp only [common, mass, count_filter]
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum, mul_left_comm]

theorem exceptional_average (m : ℝ) (U : V → Finset V) {v : ℝ}
    (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1) (hv : 0 ≤ v) :
    m * (∑ z, exceptional m U v (U z)) ≤ v := by
  let B := (Finset.univ : Finset (V × V)).filter fun p => common m U p < v
  have hb (z : V) : exceptional m U v (U z) =
      m ^ 2 * ((B.filter fun p => p ∈ U z ×ˢ U z).card : ℝ) := by
    have heq : ((U z ×ˢ U z).filter fun p => common m U p < v) =
        B.filter fun p => p ∈ U z ×ˢ U z := by
      ext p
      simp [B, and_comm]
    rw [exceptional, heq]
  have hsize : m ^ 2 * (B.card : ℝ) ≤ 1 := by
    have hc : (B.card : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2) := by
      have ht := Finset.card_le_univ B
      rw [Fintype.card_prod, ← sq] at ht
      exact_mod_cast ht
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg m)).trans ?_
    rw [← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hcap 2
  simp only [hb]
  rw [incidence_sum]
  calc
    _ ≤ m ^ 2 * ∑ _p ∈ B, v :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
        le_of_lt (Finset.mem_filter.mp hp).2) (sq_nonneg m)
    _ = m ^ 2 * B.card * v := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ v := mul_le_of_le_one_left hv hsize

/-- Select a large column with few ordered pairs of low codegree. -/
theorem select_neighbourhood (m : ℝ) (U : V → Finset V) {κ σ : ℝ}
    (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1) (hκ : 0 < κ) (hσ : 0 < σ)
    (hdense : 4 * κ ≤ m * ∑ z, mass m (U z)) :
    ∃ z, κ ≤ mass m (U z) ∧ exceptional m U (κ * σ ^ 2 / 100) (U z) ≤ σ ^ 2 / 2 := by
  let v := κ * σ ^ 2 / 100
  let b := σ ^ 2 / 2
  have hb : 0 ≤ b := by unfold b; positivity
  have hav := exceptional_average m U (v := v) hm hcap (by unfold v; positivity)
  by_contra hfail
  have hx (z : V) : b * mass m (U z) ≤ b * κ + exceptional m U v (U z) := by
    by_cases h : κ ≤ mass m (U z)
    · have hlarge : b < exceptional m U v (U z) :=
        lt_of_not_ge fun h' => hfail ⟨z, h, h'⟩
      have hsmall : mass m (U z) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ (U z))) hm).trans hcap
      exact ((mul_le_of_le_one_right hb hsmall).trans hlarge.le).trans
        (le_add_of_nonneg_left (mul_nonneg hb hκ.le))
    · exact (mul_le_mul_of_nonneg_left (not_le.mp h).le hb).trans
        (le_add_of_nonneg_right (by unfold exceptional; positivity))
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun z _ => hx z) hm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at hsum
  have ht := mul_le_mul_of_nonneg_right hcap (mul_nonneg hb hκ.le)
  have hd := mul_le_mul_of_nonneg_left hdense hb
  have hp : 0 < κ * σ ^ 2 := by positivity
  unfold b at hsum ht hd
  unfold v at hsum hav
  linarith only [ht, hd, hp, hsum, hav]

/-- Double counting on a rectangle of two possibly overlapping subsets. -/
theorem rectangle_sum (m : ℝ) (U : V → Finset V) (S T : Finset V) :
    m ^ 2 * (∑ p ∈ S ×ˢ T, common m U p) =
      m * ∑ w, mass m (S ∩ U w) * mass m (T ∩ U w) := by
  rw [← incidence_sum]
  refine congrArg (fun r : ℝ => m * r) (Finset.sum_congr rfl fun w _ => ?_)
  have heq : ((S ×ˢ T).filter fun p => p ∈ U w ×ˢ U w) =
      (S ∩ U w) ×ˢ (T ∩ U w) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_product, Nat.cast_mul, mass, mass]
  ring

theorem common_lower (m : ℝ) (U : V → Finset V) {σ v : ℝ}
    (hm : 0 ≤ m) (hσ : 0 ≤ σ) (hv : 0 ≤ v) {A S T : Finset V}
    (he : exceptional m U v A ≤ σ ^ 2 / 2) (hs : S ⊆ A) (ht : T ⊆ A)
    (hS : σ ≤ mass m S) (hT : σ ≤ mass m T) :
    v * σ ^ 2 / 2 ≤ m * ∑ w, mass m (S ∩ U w) * mass m (T ∩ U w) := by
  rw [← rectangle_sum]
  let P := S ×ˢ T
  let B := P.filter fun p => common m U p < v
  have hsub : B ⊆ (A ×ˢ A).filter fun p => common m U p < v := by
    intro p hp
    obtain ⟨hp',hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp'
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs hx,ht hy⟩,hb⟩
  have hbad : m ^ 2 * B.card ≤ σ ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (sq_nonneg m)).trans he
  have hsize : σ ^ 2 ≤ m ^ 2 * P.card := by
    calc
      _ ≤ mass m S * mass m T := by rw [sq]; exact mul_le_mul hS hT hσ (hσ.trans hS)
      _ = _ := by unfold P mass; rw [Finset.card_product, Nat.cast_mul]; ring
  have hpt (p : V × V) :
      v ≤ common m U p + (if common m U p < v then v else 0) := by
    split
    · exact le_add_of_nonneg_left (by unfold common mass; positivity)
    · rename_i hn
      rw [add_zero]
      exact le_of_not_gt hn
  have hsum := Finset.sum_le_sum (s := P) fun p _ => hpt p
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg m)
  change v * σ ^ 2 / 2 ≤ m ^ 2 * ∑ p ∈ P, common m U p
  unfold B at hbad
  linarith only [hmul, mul_le_mul_of_nonneg_right hbad hv, mul_le_mul_of_nonneg_right hsize hv]

end SarnakK.RobustSet
