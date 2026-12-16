module

public import SarnakK.CornerColour
public import SarnakK.CornerMonomial
public import SarnakK.CornerReadout
public import SarnakK.MarkWaveModels

/-!
# Finite reconstruction of polynomial nilsequences
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


variable {r n : ℕ} {A : Chart r} {e : Coordinates K} {L : ℝ} {F : Space r → ℂ}

theorem observation_scale (n : ℕ) (L : ℝ) :
    ∃ B : ℕ, 0 < B ∧ ∀ u : ℕ, 0 < u →
      6^n * (↑(B*u):ℝ)⁻¹ < 1 ∧ L * (3^n * (↑(B*u):ℝ)⁻¹) ≤ (u:ℝ)⁻¹ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max ((6:ℝ)^n) (L*3^n))
  have h₁ := (le_max_left _ _).trans_lt hB
  have h₂ := (le_max_right _ _).trans_lt hB
  have hb : 0 < B := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 6^n) h₁)
  refine ⟨B,hb,?_⟩
  intro u hu
  rw [Nat.cast_mul]
  constructor
  · rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact h₁.trans_le (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hu))
  rw [← mul_assoc,mul_inv,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact h₂.le)

theorem LatticeLaw.readout (ha : LatticeLaw A) (d : ℕ) (hL : 0 ≤ L)
    (hf : A.Observable L F) :
    ∃ k, ∀ n ≥ k, ∃ B C : ℕ, ∀ u : ℕ, 0 < u →
      ∀ X : 𝓞 K → Space r, LatticeTrajectory e d X →
      CornerTable (F ∘ X) n ((2*(C*(B*u))+1)^r) (u:ℝ)⁻¹ := by
  obtain ⟨k,hk⟩ := ha.completion (1+(1+2*d))
  obtain ⟨C,_,hC⟩ := ha.colour
  refine ⟨k,?_⟩
  intro n hn
  obtain ⟨B,hb,hB⟩ := observation_scale n L
  refine ⟨B,C,?_⟩
  intro u hu X hX
  obtain ⟨hs,hε⟩ := hB u hu
  obtain ⟨π,hπ⟩ := hC (B*u) (Nat.mul_pos hb hu)
  refine CornerTable.of_match (fun x => hf.unit (X x)) (π ∘ X) ?_
  intro x y t w _ _ he
  let U (b : Bits n) := X (x+faceSum b t)
  let V (b : Bits n) := X (y+faceSum b w)
  have h (b : Bits n) (hb' : b ≠ bottomBit n) :
      ∃ z, ‖gap A (U b) (V b) z‖ ≤ (↑(B*u):ℝ)⁻¹ := by
    have hp : ∃ i, b i = true := by
      by_contra! h
      exact hb' (funext fun i => Bool.eq_false_iff.mpr (h i))
    exact hπ _ _ (congrFun he ⟨b,hp⟩)
  obtain ⟨z,hz⟩ := hk n hn _ (by positivity) hs U V (hX.bitOrder x t n)
    (hX.bitOrder y w n) h
  simp only [U,V,faceSum_bottom,add_zero,gap] at hz
  simp only [Function.comp_apply]
  rw [← latticeAction_preserves hf (X x) z]
  exact (hf.lip _ _).trans ((mul_le_mul_of_nonneg_left hz hL).trans hε)

theorem Letter.corner {b : Letter} (ha : LatticeLaw b.data.chart) (e : Coordinates K) :
    ∃ k, ∀ n ≥ k, CornerFamily (latticeSignals e b) n := by
  obtain ⟨k,hk⟩ := ha.readout (e := e) b.data.degree b.data.nonneg b.obs
  refine ⟨k,?_⟩
  intro n hn u hu hp
  obtain ⟨B,C,h⟩ := hk n hn
  refine ⟨_,((Hecke.TowerBound.mul (.const 2) (.mul (.const C) (.mul (.const B) hu))).add
    (.const 1)).pow b.data.dim,?_⟩
  rintro j g ⟨X,hX,rfl⟩
  exact h (u j) (hp j) X hX

end SarnakK.Malcev
