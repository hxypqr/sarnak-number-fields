module

public import SarnakK.MarkWaveChartEntry
public import SarnakK.HeckeBridgeGridValues

/-!
# Subgroup membership on the positive cube determines the full path

Applying inverse polynomials gives a candidate subgroup trajectory.
The coordinate degree bound makes equality on a finite tensor grid
sufficient for equality on the whole ring of integers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open MvPolynomial NumberField Malcev Interpolation OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b L : ℕ} {U : Flag e S d k s}
    {g f : 𝓞 K → G}

theorem grid_ext (h : U.Arithmetic) (hL : s+1 ≤ L) (hg : g ∈ S.paths) (hf : f ∈ S.paths)
    (he : ∀ t, PositiveBox e L t → g t = f t) : g = f := by
  let z : 𝓞 K → G := g*f⁻¹
  have hz : z ∈ S.paths := S.paths.mul_mem hg (S.paths.inv_mem hf)
  have hp : Interpolation.Profile e U.space.coord s z :=
    fun i => ((U.space.graded z).mp hz i).raise (U.grade_bound i)
  have ha : GridValues e U.space.coord L 0 z := by
    intro t ht
    change ‖U.space.coord (g t * (f t)⁻¹)‖ ≤ 0
    rw [he t ht,mul_inv_cancel,h.law.zero,norm_zero]
  funext t
  let m := ⌈‖rawTime e t‖⌉₊
  have ht : ‖rawTime e t‖ ≤ (m:ℝ) := Nat.le_ceil _
  have hu : (m:ℝ) ≤ (m:ℝ)*L := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast (show 1 ≤ L by omega))
  have hh := ha.box hp hL (Nat.cast_nonneg m) le_rfl hu t ht
  rw [mul_zero,norm_le_zero_iff,← h.law.zero] at hh
  exact mul_inv_eq_one.mp (U.space.coord.injective hh)

namespace RationalChart

theorem retract (C : RationalChart U b) (hg : g ∈ S.paths) :
    ∃ y ∈ C.paths, ∀ t, g t ∈ C.ι.range → C.ι (y t) = g t := by
  choose p _ hd hp using C.backward
  let z (t) (j) := (p j).eval₂ (algebraMap ℚ ℝ) (U.space.coord (g t))
  let y (t) := C.Y.symm (z t)
  refine ⟨y,(C.graded y).mpr ?_,?_⟩
  · intro i
    simp only [y,Equiv.apply_symm_apply]
    simpa only [one_mul,z] using graded_eval₂ (algebraMap ℚ ℝ) (d := 1) (hd i)
      (x := fun v => U.space.coord (g v)) (by simpa only [one_mul] using (U.space.graded g).mp hg)
  intro t ht
  obtain ⟨x,hx⟩ := ht
  have he : z t = C.Y x := funext fun j => by rw [hp]; unfold z; rw [hx]
  rw [show y t = x by unfold y; rw [he,Equiv.symm_apply_apply],hx]

theorem image_of_grid (C : RationalChart U b) (h : U.Arithmetic) (hL : s+1 ≤ L)
    (hg : g ∈ S.paths) (he : ∀ t, PositiveBox e L t → g t ∈ C.ι.range) :
    ∀ t, g t ∈ C.ι.range := by
  obtain ⟨y,hy,ha⟩ := C.retract hg
  have h₁ := grid_ext h hL (C.inclusion.paths _ hy) hg (fun t ht => ha t (he t ht))
  exact fun t => ⟨y t,congrFun h₁ t⟩

end RationalChart
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
