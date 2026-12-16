module

public import SarnakK.KaiKBallCell

/-!
# Bounding the unsmoothed Mangoldt sum from both sides

All translations in the averaging box send the inner ball into the
original one. The reverse inclusion into the enlarged ball comes from
subtracting the same translation. Nonnegativity is used at this step.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators
open OrdinaryLaw Frequency Metric

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "M" => mixedEmbedding.mixedSpace K

namespace BallSieve.Frame

variable {e : Coordinates K} (B : Frame e) {n H : ℕ} {r : ℝ}

def sum (n : ℕ) (r : ℝ) := ∑ x ∈ B.points n r, principalMangoldt x

def smoothedSum (n H : ℕ) (r : ℝ) :=
  ∑ x ∈ B.points n r, ∑ y ∈ centredBox e H, principalMangoldt (x+y)

theorem sum_lower (hn : 0 < n) (hr : r ≤ 1) (H : ℕ) :
    B.smoothedSum n H (r-B.width n H) ≤ (centredBox e H).card * B.sum n r := by
  have hw := B.width_nonneg n H
  rw [smoothedSum,Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  let D := B.points n (r-B.width n H)
  have h : D.image (fun x => x+y) ⊆ B.points n r := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have h₁ := (B.mem_points hn (show r-B.width n H ≤ 3 by linarith) x).mp hx
    exact (B.mem_points hn (by linarith : r ≤ 3) _).mpr
      ((B.plus n x hy).trans_lt (lt_sub_iff_add_lt.mp h₁))
  have hp := Finset.sum_le_sum_of_subset_of_nonneg (f:=principalMangoldt) h
    (fun x _ _ => mangoldt_nonneg K x)
  rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)] at hp
  exact hp

theorem sum_upper (hn : 0 < n) (hr : r ≤ 1) (hw : B.width n H ≤ 1) :
    (centredBox e H).card * B.sum n r ≤ B.smoothedSum n H (r+B.width n H) := by
  rw [smoothedSum,Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  have h : (B.points n r).image (fun x => x-y) ⊆ B.points n (r+B.width n H) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have h₁ := (B.mem_points hn (by linarith : r ≤ 3) x).mp hx
    exact (B.mem_points hn (by linarith : r+B.width n H ≤ 3) _).mpr
      ((B.minus n x hy).trans_lt (add_lt_add_left h₁ _))
  have hp := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x => principalMangoldt (x+y)) h
    (fun x _ _ => mangoldt_nonneg K _)
  rw [Finset.sum_image (fun _ _ _ _ h => sub_left_injective h)] at hp
  simpa only [sum,sub_add_cancel] using hp

theorem smooth_enclosure (hn : 0 < n) (hr : r ≤ 2) (hw : B.width n H ≤ 1) :
    ∀ x ∈ B.points n r, ∀ y ∈ centredBox e H,
      x+y ∈ centredBox e ((B.L*n:ℕ):ℝ) := by
  intro x hx y hy
  have h₁ := (B.mem_points hn (by linarith : r ≤ 3) x).mp hx
  exact B.enclose hn ((B.plus n x hy).trans_lt (by linarith))

theorem smooth_bounds (hn : 0 < n) (hr : r ≤ 1) (hw : B.width n H ≤ 1)
    {E : ℝ}
    (h : ∀ s : ℝ, s ≤ 2 →
      |B.smoothedSum n H s -
        (B.points n s).card * ((centredBox e H).card * (dedekindZeta_residue K)⁻¹)| ≤
        E * (centredBox e H).card) :
    ((B.points n (r-B.width n H)).card:ℝ) * (dedekindZeta_residue K)⁻¹ - E ≤ B.sum n r ∧
      B.sum n r ≤ ((B.points n (r+B.width n H)).card:ℝ) * (dedekindZeta_residue K)⁻¹ + E := by
  have hA : (0:ℝ) < (centredBox e H).card := by rw [centredBox_card]; positivity
  have hw₀ := B.width_nonneg n H
  have h₁ := (abs_le.mp (h (r-B.width n H) (by linarith))).1
  have h₂ := (abs_le.mp (h (r+B.width n H) (by linarith))).2
  constructor
  · apply le_of_mul_le_mul_left _ hA
    linarith only [h₁,B.sum_lower hn hr H]
  apply le_of_mul_le_mul_left _ hA
  linarith only [h₂,B.sum_upper hn hr hw]

end BallSieve.Frame
end SarnakK.PrimeClasses.Kai
