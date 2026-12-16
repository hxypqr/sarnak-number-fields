module

public import SarnakK.SignBridgeLocal
public import SarnakK.SignBridgeCarrier
public import SarnakK.RaisingBridgeCutLift

/-!
# Real projections of clipped local tests

Extending by zero is a linear map. The unconstrained part off
the cube can be restored by adding one zero-phase atom.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h : ℕ}

def clipped (S : Set (𝓞 K → ℂ)) (k : ℕ) : Set (𝓞 K → ℂ) :=
  {f | CutWord S k f}

omit [NumberField K] in
theorem clipped_in : S ⊆ clipped S k := by
  intro f hf
  refine ⟨f,hf,fun _ => (0,0),?_⟩
  intro x
  simp [cutAt]

omit [NumberField K] in
theorem clipped_unit (hu : ∀ f ∈ S, ∀ x, ‖f x‖ ≤ 1) :
    ∀ f ∈ clipped S k, ∀ x, ‖f x‖ ≤ 1 := by
  rintro f ⟨g,hg,q,hq⟩ x
  rw [hq]
  split
  · exact hu g hg x
  · simp

theorem cut_real (h : RealWords S) (k N : ℕ) (e : Coordinates K) :
    RealWords (cutWords e S k N) := by
  rintro u ⟨f,⟨g,hg,q,hq⟩,hu⟩ x
  rw [hu,hq]
  split
  · exact h g hg _
  · simp

def projectReal (e : Coordinates K) (h : ℕ) :
    (↥(cube e h) → ℂ) →ₗ[ℝ] (𝓞 K → ℝ) where
  toFun A x := if hx : x ∈ cube e h then (A ⟨x,hx⟩).re else 0
  map_add' := by
    intro A B
    funext x
    by_cases hx : x ∈ cube e h <;> simp [hx]
  map_smul' := by
    intro a A
    funext x
    by_cases hx : x ∈ cube e h <;> simp [hx]

theorem realize_cut_cost (model : CutModel e S) {F : 𝓞 K → ℂ} {a : ℝ}
    (hF : WaveCost (cutWords e S k h) a (fun i => F i.val)) :
    WaveCost (realWaves (cube e h) (clipped S k)) (a+1) (fun i => (F i).re) := by
  let A := projectReal e h (fun i => F i.val)
  have hm (u : ↥(cube e h) → ℂ) (hu : u ∈ cutWords e S k h) :
      WaveCost (realWaves (cube e h) (clipped S k)) 1 (projectReal e h u) := by
    obtain ⟨f,hf,he⟩ := hu
    refine .atom ⟨f,hf,clipped_unit model.unit _ hf,1,by simp,?_⟩
    intro i hi
    simp [projectReal,hi,he]
  have hA := hF.map _ zero_le_one hm
  rw [one_mul] at hA
  obtain ⟨f,hf,_⟩ := model.active
  have hB : WaveCost (realWaves (cube e h) (clipped S k)) 1
      ((fun i => (F i).re) - A) := by
    refine .atom ⟨f,clipped_in hf,model.unit _ hf,0,by simp,?_⟩
    intro i hi
    simp [A,projectReal,hi]
  simpa only [show projectReal e h (fun i => F i.val) = A from rfl,add_sub_cancel] using hA.add hB

end SarnakK.WeightedDescent.Harmonic
