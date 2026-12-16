module

public import SarnakK.MarkWaveFibre

/-!
# Transport of lift comparison through an observable-preserving quotient

Group coordinates and lattice-quotient coordinates yield identical
tests as soon as the observable descends. Surjectivity is required
only for the collection of admissible global trajectories.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Fibre
open NumberField Hecke Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k N : ℕ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {w : Track ↥(cube e N)} {ρ t : ℝ}

structure Projection (G H : Fibre K) where
  map : G.X → H.X
  read : ∀ x, H.read (map x) = G.read x
  onto : ∀ z ∈ H.paths, ∃ y ∈ G.paths, ∀ x, z x = map (y x)
  push : ∀ y ∈ G.paths, map ∘ y ∈ H.paths

def project (G : Fibre K) {X : Type} (p : G.X → X)
    (f : X → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) : Fibre K where
  X := X
  paths := (fun y => p ∘ y) '' G.paths
  read := f
  bounded := hf
  rank := G.rank

def projection (G : Fibre K) {X : Type} (p : G.X → X)
    (f : X → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (h : ∀ x, f (p x) = G.read x) :
    Projection G (G.project p f hf) where
  map := p
  read := h
  onto := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,fun _ => rfl⟩
  push := fun y hy => ⟨y,hy,rfl⟩

variable {G H : Fibre K}

theorem Projection.comparison (a : Projection G H)
    (h : (H.problem k P w).comparison ρ t) :
    (G.problem k P w).comparison ρ t := by
  obtain ⟨E,hE,hg⟩ := h
  refine ⟨E,hE,?_⟩
  rintro d r hr _ ⟨z,hz,B,rfl⟩ y ⟨v,hv,he⟩
  let v' := fun x : Slice (cubeClasses e P N) d r =>
    (w.atSite x.val,a.map (v (sliceShift P (cubePoints e N) d r x)))
  obtain ⟨x,⟨x',hx',hx⟩,ht⟩ := hg d r hr (H.evaluate w z B)
    ⟨_,hz,B,rfl⟩ v' ⟨_,a.push v hv,fun _ => rfl⟩
  obtain ⟨g,hg',hg''⟩ := a.onto x' hx'
  refine ⟨fun x => (w.atSite x,g x.val),⟨g,hg',fun _ => rfl⟩,?_⟩
  simpa only [evaluate,v',hx,hg'',he,a.read] using ht

theorem comparison_of_project {X : Type} {p : G.X → X}
    {f : X → ℂ} {hf : ∀ z, ‖f z‖ ≤ 1} (he : ∀ x, f (p x) = G.read x)
    (h : ((G.project p f hf).problem k P w).comparison ρ t) :
    (G.problem k P w).comparison ρ t :=
  (G.projection p f hf he).comparison h

end SarnakK.PrimeTransfer.MarkWave.Fibre
