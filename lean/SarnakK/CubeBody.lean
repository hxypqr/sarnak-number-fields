module

public import SarnakK.KaiForms

/-!
# The real parameter body of a centred cube

The first coordinate at each place is the origin. The other
coordinates are the increments. All the vertex constraints are
imposed at once, including the empty vertex.
-/

@[expose] public section
noncomputable section
namespace SarnakK.KaiForms
open MeasureTheory Filter Topology Metric
open scoped Classical

abbrev Axis (d m : ℕ) := Fin d × Option (Fin m)

variable {d m : ℕ}

def corner (s : Finset (Fin m)) (i : Fin d) : (Axis d m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x (i,none) + ∑ j ∈ s, x (i,some j)
  map_add' x y := by simp only [Pi.add_apply,Finset.sum_add_distrib]; ring
  map_smul' t x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum]

def cubeBody (d m : ℕ) : Set (Axis d m → ℝ) :=
  {x | ∀ s : Finset (Fin m), ∀ i : Fin d, |corner s i x| ≤ 1}

theorem cubeBody_convex (d m : ℕ) : Convex ℝ (cubeBody d m) := by
  intro x hx y hy a b ha hb hab s i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  simpa only [mul_one,hab] using
    (add_le_add (mul_le_mul_of_nonneg_left (hx s i) ha) (mul_le_mul_of_nonneg_left (hy s i) hb))

theorem cubeBody_closed (d m : ℕ) : IsClosed (cubeBody d m) := by
  unfold cubeBody
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun i =>
    isClosed_le (corner s i).continuous_of_finiteDimensional.abs continuous_const

theorem cubeBody_coord {x : Axis d m → ℝ} (hx : x ∈ cubeBody d m) (a : Axis d m) :
    ‖x a‖ ≤ 2 := by
  obtain ⟨i,_ | j⟩ := a
  · have h : |x (i,none)| ≤ 1 := by
      simpa [corner] using hx ∅ i
    rw [Real.norm_eq_abs]
    exact h.trans (by norm_num)
  · have h : |x (i,none)| ≤ 1 := by simpa [corner] using hx ∅ i
    have h' : |x (i,none) + x (i,some j)| ≤ 1 := by simpa [corner] using hx {j} i
    rw [Real.norm_eq_abs]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    obtain ⟨h₃,h₄⟩ := abs_le.mp h'
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cubeBody_bounded (d m : ℕ) : Bornology.IsBounded (cubeBody d m) := by
  apply (isBounded_closedBall (x := (0 : Axis d m → ℝ)) (r := 2)).subset
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr (cubeBody_coord hx)

theorem cubeBody_neighbourhood (d m : ℕ) : cubeBody d m ∈ 𝓝 (0 : Axis d m → ℝ) := by
  have he (s : Finset (Fin m)) (i : Fin d) :
      ∀ᶠ x in 𝓝 (0 : Axis d m → ℝ), |corner s i x| ≤ 1 := by
    exact ((corner s i).continuous_of_finiteDimensional.abs.tendsto 0).eventually
      (Iic_mem_nhds (by simp : |corner s i 0| < 1))
  change ∀ᶠ x in 𝓝 (0 : Axis d m → ℝ), ∀ s i, |corner s i x| ≤ 1
  exact eventually_all.mpr fun s => eventually_all.mpr (he s)

theorem cubeBody_volume_pos (d m : ℕ) : 0 < volume.real (cubeBody d m) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume (cubeBody_neighbourhood d m)).ne'
    (cubeBody_bounded d m).measure_lt_top.ne

theorem cubeBody_frontier (d m : ℕ) : volume (frontier (cubeBody d m)) = 0 :=
  (cubeBody_convex d m).addHaar_frontier volume

end SarnakK.KaiForms
