module

public import SarnakK.MarkWaveSignals

/-!
# Replacing polynomial coordinate paths by quotient-valued paths

The tuple of witnesses follows one path in the product group. The
target runs through all graded paths in a separate group.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {U : Finset Letter} {d : Grades} {n : ℕ}

def GroupPath.from_uniform (b : Letter) (M : Realization b.data)
    {x : 𝓞 K → Space b.data.dim} (hx : LatticeTrajectory e b.data.degree x) :
    GroupPath e where
  toGroupSignal := GroupSignal.realization e b M
  path := M.law.coord.symm ∘ x
  mem := M.law.from_coords (fun i => (hx i).raise (M.degree_le i))

namespace Witness

variable (M : ∀ b ∈ U, Realization b.data)

def asGroupPath (z : Witness e U) : GroupPath e := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none => exact (GroupPath.constant e).phase a ha
  | some i =>
    exact (GroupPath.from_uniform i.val (M i.val i.property) (e := e) (x := x) hx).phase a ha

theorem asGroupPath_read (z : Witness e U) (v : 𝓞 K) :
    (asGroupPath M z).signal v = z.read (z.path v) := by
  obtain ⟨t,a,ha,x,hx⟩ := z
  cases t with
  | none => rfl
  | some i =>
    exact congrArg (a * ·) ((M i.val i.property).descend_point i.val.obs (x v))

def productPath (z : Fin n → Witness e U) (hn : 0 < n) : GroupPath e :=
  GroupPath.tuple (fun i => asGroupPath M (z i)) hn

theorem product_read (z : Fin n → Witness e U) (hn : 0 < n) (N : ℕ) (v : ↥(cube e N)) :
    (track z hn N).read ((track z hn N).atSite v) =
      ((productPath M z hn).track N).read (((productPath M z hn).track N).atSite v) := by
  change _ = (productPath M z hn).signal v.val
  rw [productPath,GroupPath.tuple_signal]
  simp only [asGroupPath_read]
  rfl

end Witness

namespace Fibre

def graded_projection (e : Coordinates K) {b : Letter} (M : Realization b.data)
    (hd : d b = M.profile) :
    Projection (graded e d b) ((GroupSignal.realization e b M).fibre b.data.dim) where
  map := M.point
  read := M.descend_point b.obs
  onto := by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨M.law.coord ∘ g,?_,fun v => (M.point_coord (g v)).symm⟩
    change GradedPath e (d b) _
    rw [hd]
    exact M.law.mem_paths.mp hg
  push := by
    intro x hx
    change GradedPath e (d b) x at hx
    rw [hd] at hx
    exact ⟨_,M.law.from_coords hx,rfl⟩

variable {k N : ℕ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)]
    {w w' : Track ↥(cube e N)} {G : Fibre K} {ρ t : ℝ}

theorem comparison_of_signal
    (hw : ∀ v, w.read (w.atSite v) = w'.read (w'.atSite v))
    (h : (G.problem k P w').comparison ρ t) : (G.problem k P w).comparison ρ t := by
  obtain ⟨E,hE,hh⟩ := h
  refine ⟨E,hE,?_⟩
  rintro d r hr _ ⟨z,hz,B,rfl⟩ y ⟨f,hf,hy⟩
  let y' := fun v : Slice (cubeClasses e P N) d r =>
    (w'.atSite v.val,f (sliceShift P (cubePoints e N) d r v))
  obtain ⟨x,⟨g,hg,hx⟩,he⟩ := hh d r hr _ ⟨z,hz,B,rfl⟩ y' ⟨f,hf,fun _ => rfl⟩
  refine ⟨fun v => (w.atSite v,g v.val),⟨g,hg,fun _ => rfl⟩,?_⟩
  simpa only [evaluate,y',hx,hy,hw] using he

end Fibre
end SarnakK.PrimeTransfer.MarkWave
