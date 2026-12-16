module

public import SarnakK.RowSignGeometry
public import SarnakK.CornerRange

/-!
# Absolute bounds on each divided residue slice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open scoped ComplexConjugate
variable {N H s : ℕ} {B : Finset (𝓞 K)}

theorem corner_density (e : Coordinates K) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧
      ∀ (A : BallSupply K) (P h : ℕ), D ≤ h → ∀ p ∈ A.T P, ∀ r : LatticeClass p,
        let B := sliceSupport (cube e (P*h)) p r
        (↑(D*h):ℝ)^dK ≤ C * (B.card:ℝ) ∧
        ∀ x ∈ B, ∀ j, |(e x j : ℝ)| ≤ ↑(D*h) := by
  obtain ⟨c,hc,h⟩ := slice_geometry e
  obtain ⟨D,hD⟩ := exists_nat_gt c
  have hc' : 0 < c := by linarith
  have hd : 0 < D := by exact_mod_cast hc'.trans hD
  refine ⟨(D*D)^dK,D,by positivity,hd,?_⟩
  intro A P l hl p hp r B
  obtain ⟨hB,hb⟩ := h A P l (hD.le.trans (by exact_mod_cast hl)) p hp r
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg ((D*D)^dK)))
    push_cast
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← mul_div_assoc,le_div_iff₀ hc']
    calc
      _ ≤ (D:ℝ) * l * D := by gcongr
      _ = _ := by ring
  · intro x hx j
    apply (hb x hx j).trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg _)

theorem SideRange.index_le {i l : ℕ} (hs : SideRange i l) : i ≤ l := by
  have hl : i+1 ≤ (i+1)^7 := Nat.le_self_pow (by decide) _
  rcases hs.2 with h|h
  · exact (Nat.le_succ i).trans (hl.trans h.1)
  · exact (Nat.le_succ i).trans (hl.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans h))

end SarnakK.PrimeTransfer.MarkWave
