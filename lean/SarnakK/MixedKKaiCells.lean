module

public import SarnakK.AffineClassBody

/-!
# Lattice cells for a shifted cube body
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer
open scoped Classical BigOperators ComplexConjugate


variable {ι X : Type} [Fintype ι]

def unitCell (z : ι → ℤ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (z i : ℝ) ((z i:ℝ)+1))

theorem unitCell_measure (z : ι → ℤ) : volume (unitCell z) = 1 := by
  simp [unitCell,Real.volume_pi_Ico]

theorem unitCell_measurable (z : ι → ℤ) : MeasurableSet (unitCell z) :=
  (measurableSet_pi (Set.to_countable _)).mpr (Or.inl fun _ _ => measurableSet_Ico)

omit [Fintype ι] in
theorem mem_cell {z : ι → ℤ} {x : ι → ℝ} :
    x ∈ unitCell z ↔ (fun i => ⌊x i⌋) = z := by
  rw [funext_iff]
  simp [unitCell,Set.mem_pi,Int.floor_eq_iff]

omit [Fintype ι] in
theorem cell_close {z : ι → ℤ} {x : ι → ℝ}
    (h : x ∈ unitCell z) (i : ι) : |x i - (z i:ℝ)| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := h i (Set.mem_univ i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tiles_volume (e : X ≃ (ι → ℤ)) (D : Finset X) :
    volume (⋃ z ∈ D, unitCell (e z)) = D.card := by
  have hd : Set.PairwiseDisjoint (D : Set X) (fun z => unitCell (e z)) := by
    intro z _ y _ hzy
    exact Set.disjoint_left.mpr fun _ hz hy =>
      hzy (e.injective ((mem_cell.mp hz).symm.trans (mem_cell.mp hy)))
  rw [measure_biUnion_finset hd (fun _ _ => unitCell_measurable _)]
  simp [unitCell_measure]

variable {d m : ℕ}
local notation "E" => (Axis d m → ℝ)

theorem corner_close (s : Finset (Fin m)) (i : Fin d) {x y : E}
    (h : ∀ j, |y j - x j| ≤ 1) :
    |corner s i (y-x)| ≤ m + (1:ℝ) := by
  change |y (i,none) - x (i,none) +
      ∑ j ∈ s, (y (i,some j)-x (i,some j))| ≤ _
  refine (abs_add_le ..).trans ((add_le_add (h (i,none))
    ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (s:=s) fun j _ => h (i,some j)))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,add_comm]
  have hs : s.card ≤ m := by simpa using Finset.card_le_univ s
  exact add_le_add_left (by exact_mod_cast hs) _

theorem mem_affine {x b : E} {q r : ℝ} (hr : 0 < r) :
    x ∈ affineBody b q r ↔ ∀ s i, |corner s i (b + q • x)| ≤ r := by
  change (∀ s i, |corner s i (r⁻¹ • (b + q • x))| ≤ 1) ↔ _
  simp only [map_smul,smul_eq_mul,← div_eq_inv_mul,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]

theorem affine_expand {x y b : E} {q r r' : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hr' : r+q*(m+1) ≤ r') (hx : x ∈ affineBody b q r)
    (h : ∀ j, |y j-x j| ≤ 1) : y ∈ affineBody b q r' := by
  refine (mem_affine ((show 0 < r+q*(m+1) by positivity).trans_le hr')).mpr fun s i => ?_
  have hxy : b+q • y = b+q • x+q • (y-x) := by rw [smul_sub]; abel
  rw [hxy,map_add,map_smul,smul_eq_mul]
  refine (abs_add_le ..).trans (le_trans ?_ hr')
  rw [abs_mul,abs_of_pos hq]
  exact add_le_add ((mem_affine hr).mp hx s i)
    (mul_le_mul_of_nonneg_left (corner_close s i h) hq.le)

theorem lattice_sandwich (e : X ≃ (Axis d m → ℤ)) (D : Finset X)
    (b : E) {q r : ℝ} (hq : 0 < q) (hr : q*(m+1) < r)
    (hD : ∀ z, z ∈ D ↔ (fun j => (e z j : ℝ)) ∈ affineBody b q r) :
    volume.real (affineBody b q (r-q*(m+1))) ≤ D.card ∧
    (D.card:ℝ) ≤ volume.real (affineBody b q (r+q*(m+1))) := by
  let T := ⋃ z ∈ D, unitCell (e z)
  have hT : volume T = D.card := tiles_volume e D
  have ht : volume.real T = D.card := by rw [measureReal_def,hT]; simp
  have hr₀ := (show 0 < q*(m+1) by positivity).trans hr
  have hr₁ : 0 < r+q*(m+1) := by positivity
  have hv : volume (affineBody b q (r+q*(m+1))) ≠ ⊤ := by
    intro hv
    have hp : 0 < volume.real (affineBody b q (r+q*(m+1))) := by
      rw [affineBody_volume b hq hr₁]
      have := cubeBody_volume_pos d m
      positivity
    simp [measureReal_def,hv] at hp
  rw [← ht]
  constructor
  · refine measureReal_mono ?_ (by rw [hT]; finiteness)
    intro x hx
    let z := e.symm (fun i => ⌊x i⌋)
    have hz : x ∈ unitCell (e z) := mem_cell.mpr (e.apply_symm_apply _).symm
    refine Set.mem_iUnion₂.mpr ⟨z,(hD z).mpr ?_,hz⟩
    exact affine_expand hq (sub_pos.mpr hr) (by linarith) hx
      fun j => (abs_sub_comm ..).le.trans (cell_close hz j)
  refine measureReal_mono ?_ hv
  intro x hx
  obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp hx
  exact affine_expand hq hr₀ le_rfl ((hD z).mp hz) (cell_close h)

end SarnakK.PrimeClasses.Kai
