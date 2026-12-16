module

public import SarnakK.CentredVolume

/-!
# A finite lattice point sandwich for every affine cube class
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

open Metric
variable {d m : ℕ}
local notation "E" => Axis d m → ℝ

private theorem corner_bound (s : Finset (Fin m)) (i : Fin d) {x : E}
    (hx : ‖x‖ ≤ 1) : |corner s i x| ≤ (m:ℝ)+1 := by
  have h (a : Axis d m) : |x a| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hx
  have hc : s.card ≤ m := by simpa using Finset.card_le_univ s
  change |x (i,none) + ∑ j ∈ s, x (i,some j)| ≤ _
  rw [add_comm (m:ℝ)]
  refine (abs_add_le _ _).trans (add_le_add (h _) ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ => h (i,some j))).trans (by simpa using hc))

private theorem belongs {b x : E} {q r : ℝ} (hr : 0 < r) :
    x ∈ affineBody b q r ↔ ∀ s : Finset (Fin m), ∀ i, |corner s i (b + q • x)| ≤ r := by
  change (∀ s : Finset (Fin m), ∀ i, |corner s i (r⁻¹ • (b + q • x))| ≤ 1) ↔ _
  refine forall_congr' fun s => forall_congr' fun i => ?_
  rw [map_smul,smul_eq_mul,← div_eq_inv_mul,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]

private theorem thicken {b x y : E} {q r t : ℝ} (hq : 0 < q) (hr : 0 < r)
    (ht : r + q * ((m:ℝ)+1) ≤ t) (hx : x ∈ affineBody b q r) (hy : dist y x ≤ 1/2) :
    y ∈ affineBody b q t := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine (belongs hp).mpr fun s i => ?_
  rw [show b + q • y = (b + q • x) + q • (y-x) by rw [smul_sub]; abel,
    map_add,map_smul,smul_eq_mul]
  refine (abs_add_le _ _).trans ((add_le_add ((belongs hr).mp hx s i) ?_).trans ht)
  rw [abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left (corner_bound s i
    ((dist_eq_norm y x ▸ hy).trans (by norm_num))) hq.le

private theorem affine_finite (b : E) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    volume (affineBody b q r) ≠ ⊤ := by
  have hp : 0 < volume.real (affineBody b q r) := by
    rw [affineBody_volume b hq hr]
    have := cubeBody_volume_pos d m
    positivity
  intro he
  rw [measureReal_def,he,ENNReal.toReal_top] at hp
  exact lt_irrefl _ hp

/-- Open cells are disjoint and closed cells cover. The lattice origin
may be translated by an arbitrary vector. -/
theorem affine_sandwich {X : Type} (e : X ≃ (Axis d m → ℤ))
    (D : Finset X) (b : E) {q r : ℝ} (hq : 0 < q) (hr : q * ((m:ℝ)+1) < r)
    (hD : ∀ z, (fun i => (e z i:ℝ)) ∈ affineBody b q r ↔ z ∈ D) :
    volume.real (affineBody b q (r - q*((m:ℝ)+1))) ≤ D.card ∧
      (D.card:ℝ) ≤ volume.real (affineBody b q (r + q*((m:ℝ)+1))) := by
  let z (x : X) : E := fun i => (e x i:ℝ)
  have hr' : 0 < r := lt_trans (by positivity) hr
  constructor
  · let F (x : X) := closedBall (z x) (1/2)
    have hsub : affineBody b q (r - q*((m:ℝ)+1)) ⊆ ⋃ x ∈ D, F x := by
      intro y hy
      let x := e.symm fun i => round (y i)
      have hx : dist y (z x) ≤ 1/2 := by
        rw [dist_eq_norm]
        refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => ?_
        rw [Pi.sub_apply,Real.norm_eq_abs]
        simp only [z,x,e.apply_symm_apply]
        exact abs_sub_round (y i)
      have hmem := (hD x).mp (thicken hq (sub_pos.mpr hr) (by linarith) hy
        (by rwa [dist_comm]))
      exact Set.mem_iUnion₂.mpr ⟨x,hmem,mem_closedBall.mpr hx⟩
    have hvol (x) : volume (F x) = 1 := by
      simp [F]
    have hfin : volume (⋃ x ∈ D, F x) ≠ ⊤ :=
      measure_biUnion_ne_top D.finite_toSet (fun i _ => by rw [hvol]; norm_num)
    refine (measureReal_mono (μ := volume) hsub hfin).trans
      ((measureReal_biUnion_finset_le D F).trans ?_)
    simp [measureReal_def,hvol]
  let F (x : X) := ball (z x) (1/2)
  have hsub : (⋃ x ∈ D, F x) ⊆ affineBody b q (r + q*((m:ℝ)+1)) :=
    Set.iUnion₂_subset fun x hx y hy => thicken hq hr' le_rfl ((hD x).mpr hx)
      (mem_ball.mp hy).le
  have hd : Set.PairwiseDisjoint (↑D) F := by
    intro x _ y _ hne
    refine Set.disjoint_left.mpr fun a hx hy => hne (e.injective ?_)
    have hd : dist (z x) (z y) < 1 := by
      have h₁ : dist a (z x) < 1/2 := mem_ball.mp hx
      have h₂ : dist a (z y) < 1/2 := mem_ball.mp hy
      rw [dist_comm] at h₁
      exact (dist_triangle _ a _).trans_lt (by linarith)
    funext i
    have hi := (dist_le_pi_dist (z x) (z y) i).trans_lt hd
    rw [Real.dist_eq] at hi
    have hh : |e x i - e y i| < (1:ℤ) := by unfold z at hi; exact_mod_cast hi
    obtain ⟨_,_⟩ := abs_lt.mp hh
    omega
  have hvol (x) : volume (F x) = 1 := by
    simp [F]
  have ht := measureReal_mono (μ := volume) hsub (affine_finite b hq (by positivity))
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
      (fun i _ => by rw [hvol]; norm_num)] at ht
  simpa [measureReal_def,hvol] using ht

end SarnakK.PrimeClasses
