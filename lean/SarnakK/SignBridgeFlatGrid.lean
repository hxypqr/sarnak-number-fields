module

public import SarnakK.SignBridgeLiftAccessible

/-!
# A cubical grid with overlap bounded by five to the dimension
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {ι : Type} [Fintype ι] {K : ℝ}

def cell (K : ℝ) (x : ι → ℝ) : ι → ℤ := fun i => ⌊x i / K⌋

def centre (K : ℝ) (p : ι → ℤ) : ι → ℝ := fun i => (p i:ℝ)*K

def overlap (ι : Type) [Fintype ι] := (5:ℝ)^Fintype.card ι

theorem centre_close (hk : 0 < K) (x : ι → ℝ) : ‖x - centre K (cell K x)‖ ≤ K := by
  rw [pi_norm_le_iff_of_nonneg hk.le]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
  unfold centre cell
  have h₁ := (le_div_iff₀ hk).mp (Int.floor_le (x i/K))
  have h₂ := (div_lt_iff₀ hk).mp (Int.lt_floor_add_one (x i/K))
  constructor <;> linarith only [h₁,h₂,hk]

theorem box_overlap (hk : 0 < K) (x : ι → ℝ) (S : Finset (ι → ℤ)) :
    ((S.filter fun p => ‖x - centre K p‖ ≤ 2*K).card:ℝ) ≤ overlap ι := by
  let U := S.filter fun p => ‖x - centre K p‖ ≤ 2*K
  let B := Finset.Icc (-2:ℤ) 2
  have hB : B.card = 5 := by rw [Int.card_Icc]; decide
  have hm (p : ↥U) (i : ι) : p.val i - cell K x i ∈ B := by
    have h := (norm_le_pi_norm (x - centre K p.val) i).trans
      (Finset.mem_filter.mp p.property).2
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at h
    change -(2*K) ≤ x i - (p.val i:ℝ)*K ∧ x i - (p.val i:ℝ)*K ≤ 2*K at h
    have hl : x i/K ≤ (p.val i:ℝ)+2 := (div_le_iff₀ hk).mpr (by linarith only [h.2])
    have hu : (p.val i:ℝ)-2 ≤ x i/K := (le_div_iff₀ hk).mpr (by linarith only [h.1])
    have ha : cell K x i ≤ p.val i + 2 := by
      exact_mod_cast (Int.floor_le (x i/K)).trans hl
    have hb : p.val i - 2 ≤ cell K x i := Int.le_floor.mpr (by push_cast; exact hu)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let f (p : ↥U) (i : ι) : ↥B := ⟨_,hm p i⟩
  have hinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    funext i
    exact sub_left_inj.mp (congrArg (fun j : ↥B => j.val) (congrFun he i))
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,hB] at h
  unfold overlap
  exact_mod_cast h

end SarnakK.Flatten
