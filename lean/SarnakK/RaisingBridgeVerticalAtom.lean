module

public import SarnakK.RaisingBridgeVerticalModel
public import SarnakK.RaisingBridgeKernelPath

/-!
# Descending a nilsequence through an invariant central line

Lipschitz control uses a representative of the quotient displacement,
rather than separate lifts of the two points. The descended orbit is
the polynomial projection of the original one.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open MarkWave.Lifting

variable {p : Presentation} {M : Realization p} {s D r m E : ℕ} {e : Coordinates K}
    {c : VerticalLine M s D} {F : Space p.dim → ℂ}

def VerticalLine.Fixed (c : VerticalLine M s D) (F : Space p.dim → ℂ) :=
  ∀ x t, F (M.law.coord (x*c.line.z t)) = F (M.law.coord x)

namespace VerticalModel

variable (A : VerticalModel c r m E)

def down (F : Space p.dim → ℂ) (v : Space A.base.dim) :=
  F (M.law.coord (A.rep (A.N.law.coord.symm v)))

theorem evaluate (hi : c.Fixed F) (x : M.G) :
    A.down F (A.N.law.coord (A.π x)) = F (M.law.coord x) := by
  obtain ⟨t,ht⟩ := A.fibre x
  rw [down,Equiv.symm_apply_apply,ht,hi]

theorem observable (hF : p.chart.Observable p.L F) (hi : c.Fixed F) :
    A.base.chart.Observable A.base.L (A.down F) := by
  refine ⟨fun x => hF.unit _,?_,?_⟩
  · intro i x k
    obtain ⟨y,rfl⟩ := A.N.law.coord.surjective x
    let z := A.N.gen i ^ k
    have hz : z ∈ A.N.lattice := A.N.axis i k
    have he : A.π (A.rep y * A.rep z) = y*z := by rw [map_mul,A.right,A.right]
    have hh := A.evaluate hi (A.rep y*A.rep z)
    rw [he,M.invariant hF (A.integral _ hz)] at hh
    rw [← A.size.exactAction.power,hh]
    rw [down,Equiv.symm_apply_apply]
  intro x y
  obtain ⟨a,rfl⟩ := A.N.law.coord.surjective x
  obtain ⟨b,rfl⟩ := A.N.law.coord.surjective y
  let u := A.rep (a*b⁻¹)*A.rep b
  have he : A.π u = a := by
    unfold u
    rw [map_mul,A.right,A.right,inv_mul_cancel_right]
  have hh := A.evaluate hi u
  rw [he] at hh
  rw [hh,A.size.displacement,down,Equiv.symm_apply_apply]
  refine (hF.lip _ _).trans ?_
  rw [c.size.displacement,show u * (A.rep b)⁻¹ = A.rep (a*b⁻¹) from mul_inv_cancel_right _ _]
  exact A.lip _

def orbit (g : 𝓞 K → Space p.dim) := A.N.law.coord ∘ A.π ∘ M.law.coord.symm ∘ g

theorem orbit_degree {g : 𝓞 K → Space p.dim} (hg : LatticeTrajectory e s g) :
    LatticeTrajectory e (s*m) (A.orbit g) := by
  intro j
  simp only [orbit,Function.comp_apply,A.project,Equiv.apply_symm_apply]
  exact uniform_evaluation (f := g) (A.degree j) hg

theorem atom (A : VerticalModel c r m E) (hF : p.chart.Observable p.L F) (hi : c.Fixed F)
    {g : 𝓞 K → Space p.dim} (hg : LatticeTrajectory e s g) :
    NilAtom e r (max m (s*m)) E (F ∘ g) := by
  let b : Letter := ⟨A.base,A.down F,A.observable hF hi⟩
  refine Or.inr ⟨b,A.N,A.dim.le,A.size.mono (le_max_left _ _) le_rfl,A.orbit g,
    fun j => ((A.orbit_degree hg) j).raise (le_max_right _ _),?_⟩
  funext x
  change F (g x) = A.down F (A.N.law.coord (A.π (M.law.coord.symm (g x))))
  rw [A.evaluate hi,Equiv.apply_symm_apply]

end VerticalModel

def verticalDegree (r s : ℕ) := max (VerticalLine.order r s) (s * VerticalLine.order r s)

theorem VerticalLine.atom (hF : p.chart.Observable p.L F) (hi : c.Fixed F)
    {g : 𝓞 K → Space p.dim} (hg : LatticeTrajectory e s g) (hr : p.dim = r+1)
    (ht : VerticalChart.Ready r s D) :
    NilAtom e r (verticalDegree r s) (D^VerticalLine.order r s) (F ∘ g) := by
  obtain ⟨A⟩ := c.model hr ht
  exact A.atom hF hi hg

theorem vertical_atom (h : NilSize M s D) (x : M.G) (hc : ∀ y, Commute x y)
    (hi : x ∈ M.lattice) (hs : ‖M.law.coord x‖ ≤ D) (hn : x ≠ 1) (u : PowerFlow M x)
    (hF : p.chart.Observable p.L F)
    (hfix : ∀ y t, F (M.law.coord (y*u.z t)) = F (M.law.coord y))
    {g : 𝓞 K → Space p.dim} (hg : LatticeTrajectory e s g) (hr : p.dim = r+1)
    (ht : VerticalChart.Ready r s D) :
    NilAtom e r (verticalDegree r s) (D^VerticalLine.order r s) (F ∘ g) := by
  obtain ⟨c,_,he⟩ := VerticalLine.exists_of_point h x hc hi hs hn u
  have hfixed : c.Fixed F := by
    intro y t
    change F (M.law.coord (y*c.flow.z t)) = _
    rw [he,hfix]
  exact VerticalLine.atom hF hfixed hg hr ht

end SarnakK.PrimeTransfer
