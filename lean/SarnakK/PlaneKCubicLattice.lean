module

public import SarnakK.PlaneKCubicCoords

/-!
# Integer coordinates and the evaluation of an integral jet
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Cubic
open Malcev PrimeTransfer Heisenberg
open scoped Classical BigOperators

variable {r D : ℕ}

def whole (x : ℝ) := ∃ n : ℤ, x = n

theorem whole.add {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x+y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n,(Int.cast_add ..).symm⟩

theorem whole.mul {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x*y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m*n,(Int.cast_mul ..).symm⟩

theorem whole.sum {f : Fin r → ℝ} (hf : ∀ i, whole (f i)) : whole (∑ i, f i) := by
  unfold whole at *
  choose m hm using hf
  exact ⟨∑ i, m i,by rw [Int.cast_sum]; exact Finset.sum_congr rfl (fun i _ => hm i)⟩

structure Integral (b : H r) : Prop where
  x : ∀ i, whole (b.x i)
  a : ∀ i j, whole (b.a i j)
  y : ∀ i, whole (b.y i)
  z : whole b.z

theorem integral (b : H r) : ChainLaw.IntegralAt (coord r) b ↔ Integral b := by
  constructor
  · intro h
    have h' (i) : whole (read b i) := by rw [← read_eq]; exact h _
    exact ⟨fun i => h' (xx i),fun i j => h' (aa i j),fun i => h' (yy i),h' (zz r)⟩
  intro h i
  change whole (read b (ordered r i))
  rcases ordered r i with i|⟨i,j⟩|i|⟨⟩
  · exact h.x i
  · exact h.a i j
  · exact h.y i
  exact h.z

theorem Integral.eval {b : H r} (hb : Integral b) {v : Space r} (hv : ∀ i, whole (v i)) :
    whole (evalJet b v) :=
  (hb.z.add (whole.sum fun i => (hb.y i).mul (hv i))).add (whole.sum fun i =>
    whole.sum fun j => ((hb.a i j).mul (hv i)).mul (hv j))

theorem closed (r : ℕ) : ChainLaw.Closed (coord r) := by
  intro b c hb hc
  obtain hb := (integral b).mp hb
  obtain hc := (integral c).mp hc
  apply (integral _).mpr
  refine ⟨fun i => (hb.x i).add (hc.x i),fun i j => (hb.a i j).add (hc.a i j),
    fun i => ((hb.y i).add (hc.y i)).add ?_,?_⟩
  · exact (whole.sum fun j => (hb.a i j).mul (hc.x j)).add
      (whole.sum fun j => (hb.a j i).mul (hc.x j))
  rw [← eval_zero,eval_mul,add_zero,eval_zero]
  exact (hb.eval hc.x).add hc.z

end SarnakK.Hecke.CoordinateInverse.Cubic
