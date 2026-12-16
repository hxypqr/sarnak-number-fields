module

public import SarnakK.MarkWaveAverage
public import SarnakK.MarkWaveRanks

/-!
# The central quotient is a product problem for the averaged readout
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Fibre
open NumberField Vertical Malcev Axis Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b : Letter} {j : Fin b.data.dim} {N k i u : ℕ}
    {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {w : Track ↥(cube e N)} {ρ t : ℝ}

theorem down_comparison (hj : ∀ l, l ≤ j) (hc : Axis.Central b.data.chart j)
    (h : ((averaged e b j).problem k P w).comparison ρ t) :
    (extension e b j hj hc k P w).down.comparison ρ t := by
  obtain ⟨E,hE,he⟩ := h
  refine ⟨E,hE,?_⟩
  rintro d r hr _ ⟨_,⟨z,hz,B,rfl⟩,rfl⟩ _ ⟨y,⟨g,hg,hy⟩,rfl⟩
  let f := fun v : Slice (cubeClasses e P N) d r => ((y v).1,(y v).2.1)
  have hf : f ∈ ((averaged e b j).problem k P w).rows d r := by
    refine ⟨_,⟨g,hg,rfl⟩,fun v => ?_⟩
    exact congrArg (fun x : w.Y × Cylinder j => (x.1,x.2.1)) (hy v)
  obtain ⟨x,⟨_,⟨x',hx,rfl⟩,hx'⟩,hs⟩ := he d r hr
    ((averaged e b j).evaluate w z B) ⟨z,hz,B,rfl⟩ f hf
  let a := fun v : ↥(cube e N) => (w.atSite v,x' v.val)
  refine ⟨_,⟨a,⟨x',hx,fun _ => rfl⟩,rfl⟩,?_⟩
  let g' := fun v : ↥(cube e N) => (w.atSite v,(x' v.val).1)
  change (𝔼 v, (productShift w.Y j).average ((cylinder e b j).evaluate w z B v.val)
      ((f v).1,((f v).2,0))) ≤
    (𝔼 v, (productShift w.Y j).average ((cylinder e b j).evaluate w z B v)
      ((g' v).1,((g' v).2,0))) + t
  simp only [hx',Function.comp_apply] at hs
  simpa only [average_evaluate hj hc z B] using hs

theorem averaged_singleton (hj : ∀ l, l = j) (hk : k ≤ u) (hu : 4 ≤ u)
    (h : BaseCase e i u P N) :
    ((averaged e b j).problem k P w).comparison (ratio K i) (u:ℝ)⁻¹ := by
  let _ : Subsingleton (averaged e b j).X :=
    ⟨fun x y => funext (fun l => (l.property (hj l.val)).elim)⟩
  apply h.singleton (complex_control w.bounded) (complex_control (averaged e b j).bounded)
    hk hu hu (by omega)
  have h₀ : LatticeTrajectory e b.data.degree (fun _ => (0 : Space b.data.dim)) := by
    intro l
    exact ⟨0,by funext v; simp [Terms.eval]⟩
  exact ⟨_,_,⟨_,h₀,rfl⟩,rfl⟩

end SarnakK.PrimeTransfer.MarkWave.Fibre
