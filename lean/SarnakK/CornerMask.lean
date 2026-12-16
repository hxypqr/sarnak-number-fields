module

public import SarnakK.CornerAverage

/-!
# Selecting all the singleton vertices of a cube
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

variable (C : Finset G)

def singletonMask (t : List G) (x : G) : ℝ :=
  if ∀ h ∈ t, x+h ∈ C then 1 else 0

theorem singletonMask_cons (h : G) (t : List G) (x : G) :
    singletonMask C (h::t) x =
      singletonMask C t x * (if x+h ∈ C then 1 else 0) := by
  simp only [singletonMask,List.forall_mem_cons]
  split_ifs <;> simp_all

theorem dual_singletonMask (s : ℕ) :
    Dual s (fun t x => (singletonMask C t x : ℂ)) := by
  induction s with
  | zero => intro x; simp [singletonMask]
  | succ n ih =>
    refine ⟨fun _ y => if y ∈ C then 1 else 0,?_,fun h => ⟨_,ih,?_⟩⟩
    · intro t y
      dsimp only
      split <;> simp
    · intro t x
      by_cases hmem : x+h ∈ C <;> simp [singletonMask_cons,hmem]

variable [Fintype G]

def gateMass : ℝ := (C.card : ℝ) / Fintype.card G

theorem uniform_gate (x : G) :
    (uniform G).avg (fun h => if x+h ∈ C then (1:ℝ) else 0) = gateMass C := by
  have hh := uniform_shift (fun z => if z ∈ C then (1:ℝ) else 0) x
  simp only [add_comm _ x] at hh
  rw [hh,uniform_avg,Fintype.expect_eq_sum_div_card]
  simp [gateMass]

theorem singletonMask_avg (x : G) (s : ℕ) :
    (steps (draws G s)).avg (fun t => singletonMask C t x) = gateMass C ^ s := by
  induction s with
  | zero => simp [draws,steps_nil,singletonMask]
  | succ n ih =>
    rw [draws,List.replicate_succ,steps_cons,diff_uniform]
    change (uniform G).avg (fun h => (steps (draws G n)).avg
      (fun t => singletonMask C (h::t) x)) = _
    rw [Law.swap]
    calc
      _ = (steps (draws G n)).avg (fun t => singletonMask C t x * gateMass C) := by
        apply Law.congr
        intro t
        rw [← uniform_gate C x]
        simp only [Law.avg,singletonMask_cons,Finset.mul_expect]
      _ = _ := by
        rw [pow_succ,← ih]
        simp only [Law.avg,Finset.expect_mul]

end SarnakK.DifferenceLaw
