module

public import SarnakK.MarkWaveAxis
public import SarnakK.MarkWaveCircle
public import SarnakK.MarkWaveTests

/-!
# Polynomial trajectories on the first central cylinder
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open NumberField Vertical AddCircle Malcev
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {r d : ℕ} {j : Fin r}

namespace Malcev

theorem Terms.Spans.plus {P : Terms e} {f g : 𝓞 K → ℝ} (hf : P.Spans f)
    (hg : P.Spans g) : P.Spans (fun x => f x + g x) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  refine ⟨a+b,?_⟩
  funext x
  simp [eval,add_mul,Finset.sum_add_distrib]

theorem LatticeTrajectory.axis {x : 𝓞 K → Space r} (hx : LatticeTrajectory e d x)
    (j : Fin r) (t : ℝ) : LatticeTrajectory e d (fun v => Axis.move j t (x v)) := by
  intro i
  have hc : (Terms.monomials e 0).Spans (fun _ => if i = j then t else 0) :=
    Terms.spans_const e _
  exact (hx i).plus (hc.raise (Nat.zero_le d))

end Malcev

namespace PrimeTransfer.MarkWave
open Malcev.Axis

variable {b : Letter} {N k : ℕ} {P : Finset (𝓞 K)} {w : Track ↥(cube e N)}

def Fibre.cylinder (e : Coordinates K) (b : Letter) (j : Fin b.data.dim) : Fibre K :=
  (letter e b).project (pack j) (Axis.read j b.F) (fun _ => b.obs.unit _)

def Fibre.toCylinder (e : Coordinates K) (b : Letter) (j : Fin b.data.dim)
    (hj : ∀ i, i ≤ j) : Projection (letter e b) (cylinder e b j) :=
  (letter e b).projection _ _ _ (read_pack hj b.obs)

theorem Fibre.cylinder_translate {j : Fin b.data.dim}
    {x : 𝓞 K → Cylinder j} (hx : x ∈ (cylinder e b j).paths) (z : 𝕋) :
    (fun v => (circle j).act z (x v)) ∈ (cylinder e b j).paths := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨t,rfl,_⟩ := circle_representative z
  refine ⟨_,LatticeTrajectory.axis (e := e) (d := b.data.degree) (x := y) hy j t,?_⟩
  exact funext fun v => move_pack _ _ _

def productShift (Y : Type) (j : Fin r) : CircleShift (Y × Cylinder j) where
  act z x := (x.1,(circle j).act z x.2)
  zero x := by simp [(circle j).zero]
  add z t x := by simp [(circle j).add]

theorem Fibre.cylinder_orbit {j : Fin b.data.dim}
    {x : ↥(cube e N) → w.Y × Cylinder j}
    (hx : x ∈ ((cylinder e b j).problem k P w).orbit) (z : 𝕋) :
    (fun v => (productShift w.Y j).act z (x v)) ∈ ((cylinder e b j).problem k P w).orbit := by
  obtain ⟨y,hy,hx⟩ := hx
  refine ⟨_,cylinder_translate hy z,?_⟩
  intro v
  exact congrArg ((productShift w.Y j).act z) (hx v)

end PrimeTransfer.MarkWave
end SarnakK
