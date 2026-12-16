module

public import SarnakK.MarkWaveMasks
public import SarnakK.MarkWaveModels
public import SarnakK.HeckeBridgeKernel

/-!
# Product lifting problems for clipped lattice waves

A fibre contains one kind of local trajectory, together with its
observable. The base trajectory is fixed before invoking the
comparison theorem. On the product, the two tests interact through
their real scalar product.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

structure Fibre (K : Type) [Field K] where
  X : Type
  paths : Set (𝓞 K → X)
  read : X → ℂ
  bounded : ∀ x, ‖read x‖ ≤ 1
  rank : ℕ

structure Track (V : Type) where
  Y : Type
  atSite : V → Y
  read : Y → ℂ
  bounded : ∀ y, ‖read y‖ ≤ 1

namespace Fibre

variable {e : Coordinates K} {k N : ℕ} {P : Finset (𝓞 K)}
    {T : Finset Letter}

def letter (e : Coordinates K) (b : Letter) : Fibre K where
  X := Space b.data.dim
  paths := {x | LatticeTrajectory e b.data.degree x}
  read := b.F
  bounded := b.obs.unit
  rank := b.data.dim

def constant (K : Type) [Field K] (c : ℂ) (hc : ‖c‖ ≤ 1) : Fibre K where
  X := Unit
  paths := Set.univ
  read _ := c
  bounded _ := hc
  rank := 0

def family (e : Coordinates K) (T : Finset Letter) : Option ↥T → Fibre K
  | none => constant K 1 norm_one.le
  | some b => letter e b.val

def waves (G : Fibre K) : Set (𝓞 K → ℂ) :=
  phaseHull {f | ∃ x ∈ G.paths, f = G.read ∘ x}

theorem family_subset (b : Option ↥T) : (family e T b).waves ⊆ latticeWaves e T := by
  rintro f ⟨z,hz,g,⟨x,hx,rfl⟩,he⟩
  refine ⟨z,hz,_,?_,he⟩
  cases b with
  | none => exact Or.inr (Or.inl rfl)
  | some b => exact Or.inl (Set.mem_iUnion₂.mpr ⟨b.val,b.property,x,hx,rfl⟩)

theorem family_cases {g : 𝓞 K → ℂ} (hg : g ∈ latticeWaves e T) :
    g = 0 ∨ ∃ b : Option ↥T, g ∈ (family e T b).waves := by
  obtain ⟨z,hz,f,hf,he⟩ := hg
  rcases hf with hf|h
  · obtain ⟨b,hb,x,hx,rfl⟩ := Set.mem_iUnion₂.mp hf
    exact Or.inr ⟨some ⟨b,hb⟩,z,hz,_,⟨x,hx,rfl⟩,he⟩
  rcases h with (rfl|rfl)
  · exact Or.inr ⟨none,z,hz,1,⟨fun _ => (),Set.mem_univ _,rfl⟩,he⟩
  exact Or.inl (funext fun x => by simp [he])

def evaluate (G : Fibre K) (w : Track ↥(cube e N)) (z : ℂ) (B : Fin k → LinearCut K)
    (v : ↥(cube e N)) (y : w.Y × G.X) : ℝ :=
  dot (if ∀ i, cutAt (B i) v.val then z * G.read y.2 else 0) (w.read y.1)

def problem (G : Fibre K) (k : ℕ) (P : Finset (𝓞 K)) (w : Track ↥(cube e N)) :
    LiftProblem (cubeClasses e P N) where
  X := w.Y × G.X
  tests := {F | ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ B : Fin k → LinearCut K, F = G.evaluate w z B}
  orbit := {a | ∃ x ∈ G.paths, ∀ v, a v = (w.atSite v,x v.val)}
  rows d r := {a | ∃ x ∈ G.paths, ∀ v,
    a v = (w.atSite v.val,x (sliceShift P (cubePoints e N) d r v))}
  rank := G.rank

end Fibre
end SarnakK.PrimeTransfer.MarkWave
