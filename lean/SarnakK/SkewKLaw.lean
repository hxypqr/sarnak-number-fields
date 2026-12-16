module

public import SarnakK.SkewKDen

/-!
# A nonzero integral alternating law in the first noncommuting layer
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev PowerPath
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D : ℕ} {j : Fin p.dim}

namespace FirstBreak

open SimLift

def matrixForm (M : Realization p) (j : Fin p.dim) :
    Space p.dim →ₗ[ℝ] Space p.dim →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pair M j)
    (by intro a b c; simp [pair,mul_add,add_mul,Finset.sum_add_distrib])
    (by
      intro a b c
      simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring)
    (by intro a b c; simp [pair,mul_add,Finset.sum_add_distrib])
    (by
      intro a b c
      simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring)

def twist (M : Realization p) (j : Fin p.dim) :
    Space j.val →ₗ[ℝ] Space j.val →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y =>
    (mult M j:ℝ) * (matrixForm M j (pad j x) (pad j y) - matrixForm M j (pad j y) (pad j x)))
    (by intro a b c; simp [map_add]; ring)
    (by intro a b c; simp [map_smul]; ring)
    (by intro a b c; simp [map_add]; ring)
    (by intro a b c; simp [map_smul]; ring)

theorem twist_apply (M : Realization p) (j : Fin p.dim) (x y : Space j.val) :
    twist M j x y = (mult M j:ℝ)*(pair M j (pad j x) (pad j y) -
      pair M j (pad j y) (pad j x)) := rfl

theorem twist_jump (h : NilSize M s D) (hj : Stable M j) (x y : M.G) :
    twist M j (front j (logarithm h x)) (front j (logarithm h y)) =
      (mult M j:ℝ) * jump M j x y := by
  rw [twist_apply,jump_front h hj]

def rescale (r D : ℕ) : ℝ := 2*(r:ℝ)*r*(D:ℝ)^(r*r+1)

def law (h : NilSize M s D) (j : Fin p.dim) : SkewLaw j.val where
  B := twist M j
  alt := by intro x; rw [twist_apply,sub_self,mul_zero]
  int := by
    intro x y
    obtain ⟨a,ha⟩ := scaled_integral h j x y
    obtain ⟨b,hb⟩ := scaled_integral h j y x
    refine ⟨a-b,?_⟩
    rw [twist_apply,mul_sub,ha,hb,Int.cast_sub]
  scale := rescale p.dim D
  pos := by unfold rescale; positivity
  bound := by
    intro x y
    rw [twist_apply,mul_sub]
    exact (abs_sub _ _).trans ((add_le_add (scaled_bound h j x y)
      (scaled_bound h j y x)).trans (by unfold rescale; exact le_of_eq (by ring)))

theorem law_nonzero (h : NilSize M s D) (hj : Stable M j)
    (hn : ∃ x y, jump M j x y ≠ 0) : (law h j).B ≠ 0 := by
  obtain ⟨x,y,he⟩ := hn
  intro hz
  change twist M j = 0 at hz
  have hm : (mult M j:ℝ) ≠ 0 := (Nat.cast_pos.mpr (mult_pos M j)).ne'
  have ht := twist_jump h hj x y
  rw [hz,LinearMap.zero_apply,LinearMap.zero_apply] at ht
  exact mul_ne_zero hm he ht.symm

end FirstBreak
end SarnakK.PrimeTransfer.MarkWave.NilPair
