module

public import SarnakK.MarkWaveSubstitution
public import SarnakK.RaisingBridgeNilSize

/-!
# Quantitative closure of scalar formulas under polynomial substitutions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace PowerGrid
open Malcev MvPolynomial Hecke
variable {d j k l s : ℕ} {f g : ℕ → ℝ}

variable {I J α : Type} {X₀ : α → I → ℝ} {u : α → ℝ} {b : ℕ}

def Represented (X₀ : α → I → ℝ) (b : ℕ) (f : α → ℝ) :=
  ∃ p, PolySize b b p ∧ ∀ x, f x = p.eval₂ (algebraMap ℚ ℝ) (X₀ x)

def combine (b : ℕ) := b*b + substitutionCost b b

theorem combine_tower {b : ℕ → ℕ} (hb : TowerBound b) :
    TowerBound (fun n => combine (b n)) := (hb.mul hb).add (substitutionCost_tower hb hb)

theorem evaluation (p : MvPolynomial J ℚ) (q : J → MvPolynomial I ℚ) (x : I → ℝ) :
    (bind₁ q p).eval₂ (algebraMap ℚ ℝ) x =
      p.eval₂ (algebraMap ℚ ℝ) (fun j => (q j).eval₂ (algebraMap ℚ ℝ) x) :=
  eval₂Hom_bind₁ (algebraMap ℚ ℝ) x q p

namespace Represented

theorem mono (h : Represented X₀ b u) (hb : b ≤ k) : Represented X₀ k u := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.mono hb hb,he⟩

theorem zero (X₀ : α → I → ℝ) : Represented X₀ 1 0 := by
  refine ⟨0,⟨by simp,by simp,by simp⟩,fun _ => ?_⟩
  simp

theorem coord (X₀ : α → I → ℝ) (i : I) : Represented X₀ 1 (fun x => X₀ x i) := by
  refine ⟨X i,⟨by simp,?_,?_⟩,fun _ => by simp⟩
  · intro m
    rw [coeff_X]
    split <;> simp
  intro m
  rw [coeff_X]
  split <;> simp

theorem plug [Fintype I] [Fintype J] {p : MvPolynomial J ℚ} (hp : PolySize b b p)
    (hI : Fintype.card I ≤ b) (hJ : Fintype.card J ≤ b) {v : α → J → ℝ}
    (hv : ∀ i, Represented X₀ b (fun x => v x i))
    (he : ∀ x, u x = p.eval₂ (algebraMap ℚ ℝ) (v x)) : Represented X₀ (combine b) u := by
  choose q hq hq' using hv
  refine ⟨bind₁ q p,(hp.compose hq hJ hI).mono (Nat.le_add_right _ _) (Nat.le_add_left _ _),?_⟩
  intro x
  rw [he,evaluation]
  exact congrArg (fun y => p.eval₂ (algebraMap ℚ ℝ) y) (funext fun i => hq' i x)

theorem substitute [Fintype I] [Fintype J] {v : α → J → ℝ}
    (h : Represented v b u) (hI : Fintype.card I ≤ b) (hJ : Fintype.card J ≤ b)
    (hv : ∀ i, Represented X₀ b (fun x => v x i)) : Represented X₀ (combine b) u := by
  obtain ⟨p,hp,he⟩ := h
  exact plug hp hI hJ hv he

theorem graded {p : MvPolynomial I ℚ} {w : I → ℕ} (hw : ∀ i, 0 < w i)
    (h : PolySize b b p) (h' : weightedTotalDegree w p ≤ s) : PolySize s b p := by
  refine ⟨Finset.sup_le ?_,h.num,h.den⟩
  intro a ha
  have h₁ := (le_weightedTotalDegree w ha).trans h'
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at h₁
  exact (Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (hw i)).trans h₁

end Represented
end PowerGrid
end Lifting
end SarnakK.PrimeTransfer.MarkWave
