module

public import SarnakK.SignBridgeVertex
public import SarnakK.SignBridgeMixedLaw

/-!
# The two faces after duplicating the prime label

After deleting the origin from both cubes only the opposite
vertices contribute to the distinguished function. On translating
the base point this function is the difference at u−v.
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

variable {α β : Type}

theorem Law.cross_means (μ : Law α) (ν : Law β) (F : α → ℂ) (B : β → ℂ) :
    (μ.avg F * conj (ν.avg B)).re =
      μ.avg fun i => ν.avg fun j => (F i * conj (B j)).re := by
  have he : conj (ν.avg B) = ν.avg fun i => conj (B i) := by
    simp only [avg,Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [he,Law.swap]
  simp only [avg,Finset.expect_mul,Finset.mul_expect,Complex.re_expect]

variable {G : Type} [AddCommGroup G]

theorem Dual.conjugate {n : ℕ} {D : List G → G → ℂ} (hd : Dual n D) :
    Dual n (fun t x => conj (D t x)) := by
  induction n generalizing D with
  | zero => exact fun x => by simp [hd x]
  | succ n ih =>
    obtain ⟨B,hb,ha⟩ := hd
    refine ⟨fun t x => conj (B t x),fun t x => by simpa using hb t x,?_⟩
    intro h
    obtain ⟨A,hA,he⟩ := ha h
    exact ⟨_,ih hA,fun t x => by simp only [he,map_mul]⟩

def edge (L : List (Law G)) (f : G → ℂ) (u x : G) : ℂ :=
  (steps L).avg fun t => corner (u::t) f x

def joined (L : List (Law G)) (f : G → ℂ) (u v : G) (t : List G) (x : G) : ℂ :=
  corner (t.take L.length) (vdiff f u) x * conj (corner (t.drop L.length) (vdiff f v) x)

variable [Fintype G]

def overlap (L R : List (Law G)) (f : G → ℂ) (u v : G) : ℝ :=
  (uniform G).avg fun x => (edge L f u x * conj (edge R f v x)).re

set_option maxHeartbeats 750000 in
theorem overlap_eq (L R : List (Law G)) (f : G → ℂ) (u v : G) :
    overlap L R f u v = against (L++R) (fun x => vdiff f (u-v) (x+v)) (joined L f u v) := by
  unfold overlap edge against
  simp only [Law.cross_means]
  rw [steps_append,Law.swap]
  refine steps_congr L fun s hs => ?_
  rw [Law.swap]
  refine Law.congr _ fun t => Law.congr _ fun x => ?_
  simp only [joined,← hs,List.take_left,List.drop_left,corner,vdiff,
    show x+v+(u-v) = x+u by abel,map_mul,starRingEnd_self_apply]
  congr 1
  ring

theorem overlap_bound (L R : List (Law G)) {f : G → ℂ} (hf : UnitTest f) (u v : G) :
    (overlap L R f u v)^(2^(L.length + R.length)) ≤ mixed (L++R) (vdiff f (u-v)) := by
  have hd : Dual (L++R).length (joined L f u v) := by
    rw [List.length_append]
    exact (Dual.factors (hf.vdiff u) L.length).join (Dual.factors (hf.vdiff v) R.length).conjugate
  rw [overlap_eq,← List.length_append]
  exact (one_vertex (L++R) _ hd).trans_eq (mixed_shift _ _ v)

end SarnakK.DifferenceLaw
