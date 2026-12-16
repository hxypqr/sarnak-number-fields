module

public import SarnakK.MarkWaveSignalLift

/-!
# Realizing the product lift as a bundle over a polynomial path

The projection to the base is a group homomorphism and the kernel
is the target factor. On a row, the base is restricted by the exact
affine parametrization of that row.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {N k u r : ℕ} {P : Finset (𝓞 K)} {ρ t : ℝ}

namespace LiftProblem

variable {p a : LiftProblem (cubeClasses e P N)}

structure Simulation (p a : LiftProblem (cubeClasses e P N)) where
  map : a.X → p.X
  tests : a.tests = (fun F v x => F v (map x)) '' p.tests
  orbit : ∀ x ∈ a.orbit, map ∘ x ∈ p.orbit
  rows : ∀ d s, ∀ y ∈ p.rows d s, ∃ z ∈ a.rows d s, map ∘ z = y

theorem Simulation.comparison [∀ d, Fintype (PrimeAlphabet P d)]
    (s : Simulation p a) (h : a.comparison ρ t) : p.comparison ρ t := by
  obtain ⟨E,hE,hg⟩ := h
  refine ⟨E,hE,?_⟩
  intro d r hr F hF y hy
  obtain ⟨z,hz,rfl⟩ := s.rows _ _ _ hy
  obtain ⟨x,hx,he⟩ := hg d r hr _ (s.tests.symm ▸ Set.mem_image_of_mem _ hF) z hz
  exact ⟨_,s.orbit _ hx,he⟩

theorem Simulation.controlled (s : Simulation p a) (h : p.Controlled u) :
    a.Controlled u := by
  obtain ⟨m,hm,c,hc,hf⟩ := h
  refine ⟨m,hm,c ∘ s.map,fun _ => hc _,?_⟩
  rw [s.tests]
  rintro _ ⟨F,hF,rfl⟩
  obtain ⟨hu,q,hq,hqu,B,hB⟩ := hf F hF
  exact ⟨fun v _ => hu v _,q,hq,hqu,B,fun v w hv hw _ _ => hB v w hv hw _ _⟩

end LiftProblem

namespace GroupPath

variable (Z : GroupPath e) (Y : GroupSignal e)

def bundle (r : ℕ) : Bundle K (Z.space.G × Y.space.G) Z.space.G where
  Γ := (Z.space.product Y.space).lattice
  φ := MonoidHom.fst _ _
  paths := (Z.space.product Y.space).paths
  base := Z.path
  rank := r

def split (x : (Z.space.product Y.space).Cosets) : Z.space.Cosets × Y.space.Cosets :=
  (Z.space.left Y.space x,Z.space.right Y.space x)

theorem split_mk (x : Z.space.G × Y.space.G) :
    Z.split Y (QuotientGroup.mk x) = (QuotientGroup.mk x.1,QuotientGroup.mk x.2) := rfl

def problem (r k : ℕ) (P : Finset (𝓞 K)) (N : ℕ) : LiftProblem (cubeClasses e P N) :=
  (Z.bundle Y r).problem e N P
    ((fun F v x => F v (Z.split Y x)) '' ((Y.fibre r).problem k P (Z.track N)).tests)

def simulation (r k N : ℕ) (hp : ∀ d : ↥P, d.val ≠ 0) :
    LiftProblem.Simulation ((Y.fibre r).problem k P (Z.track N)) (Z.problem Y r k P N) where
  map := Z.split Y
  tests := rfl
  orbit := by
    rintro x ⟨f,hf,hb,hx⟩
    refine ⟨_,⟨Prod.snd ∘ f,hf.2,rfl⟩,?_⟩
    intro v
    exact (congrArg (Z.split Y) (hx v)).trans
      ((Z.split_mk Y _).trans (Prod.ext (congrArg QuotientGroup.mk (hb _)) rfl))
  rows := by
    rintro d s y ⟨_,⟨g,hg,rfl⟩,hy⟩
    let a := origin e N P d s
    let f : 𝓞 K → Z.space.G × Y.space.G := fun t => (Z.path (site a d.val t),g t)
    let z := fun v : Slice (cubeClasses e P N) d s =>
      (QuotientGroup.mk (f (address e N P d s v)) : (Z.space.product Y.space).Cosets)
    refine ⟨z,⟨f,⟨Z.space.affine Z.mem a d.val,hg⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩
    funext v
    refine (Z.split_mk Y _).trans (Eq.trans ?_ (hy v).symm)
    exact Prod.ext (congrArg (fun t => QuotientGroup.mk (Z.path t)) (site_address (hp d) v)) rfl

theorem compact (hp : ∀ d : ↥P, d.val ≠ 0) (hk : k ≤ u) (hu : 4 ≤ u) :
    (Z.problem Y r k P N).Controlled u :=
  (Z.simulation Y r k N hp).controlled ((Y.fibre r).compact hk hu)

end GroupPath
end SarnakK.PrimeTransfer.MarkWave
