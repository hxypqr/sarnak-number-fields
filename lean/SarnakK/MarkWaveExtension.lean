module

public import SarnakK.MarkWaveCylinder

/-!
# A central extension for actual clipped product trajectories
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Vertical AddCircle Malcev Axis Hecke
open scoped Classical BigOperators

local notation "𝕋" => AddCircle (1:ℝ)
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b : Letter} {N k : ℕ} {P : Finset (𝓞 K)} {w : Track ↥(cube e N)} {j : Fin b.data.dim}

theorem Fibre.cylinder_motion (hj : ∀ i, i ≤ j) (hc : Axis.Central b.data.chart j)
    {F : ↥(cube e N) → w.Y × Cylinder j → ℝ}
    (h : F ∈ ((cylinder e b j).problem k P w).tests) (v : ↥(cube e N))
    (x : w.Y × Cylinder j) (z : 𝕋) :
    |F v x - F v ((productShift w.Y j).act z x)| ≤ b.data.L * ‖z‖ := by
  obtain ⟨a,ha,B,rfl⟩ := h
  have hl := b.data.nonneg
  change |dot (if ∀ i, cutAt (B i) v.val then a * Axis.read j b.F x.2 else 0) (w.read x.1) -
    dot (if ∀ i, cutAt (B i) v.val then a * Axis.read j b.F ((circle j).act z x.2) else 0)
      (w.read x.1)| ≤ _
  split
  · have hu : ‖a * Axis.read j b.F ((circle j).act z x.2)‖ ≤ 1 := by
      rw [norm_mul,ha,one_mul]
      exact b.obs.unit _
    refine (dot_dist _ _ (w.bounded _) hu).trans ?_
    rw [sub_self,norm_zero,add_zero,← mul_sub,norm_mul,ha,one_mul]
    exact read_variation hj b.obs hl hc _ _
  rw [sub_self,abs_zero]
  positivity

def Fibre.extension (e : Coordinates K) (b : Letter) (j : Fin b.data.dim) (hj : ∀ i, i ≤ j)
    (hc : Axis.Central b.data.chart j) (k : ℕ) (P : Finset (𝓞 K)) (w : Track ↥(cube e N)) :
    LiftProblem.Extension ((cylinder e b j).problem k P w) where
  X := w.Y × Base j
  proj x := (x.1,x.2.1)
  sectionMap x := (x.1,(x.2,0))
  shift := productShift w.Y j
  cover x := ⟨x.2.2,by
    change (x.1,(x.2.1,x.2.2 + 0)) = _
    rw [add_zero]
    rfl⟩
  L := b.data.L
  L_nonneg := b.data.nonneg
  motion _ h := cylinder_motion hj hc h
  translate _ h := cylinder_orbit h
  pos := Nat.zero_lt_of_lt j.isLt

theorem Fibre.letter_comparison [∀ d, Fintype (PrimeAlphabet P d)]
    (hj : ∀ i, i ≤ j) {ρ t : ℝ}
    (h : ((cylinder e b j).problem k P w).comparison ρ t) :
    ((letter e b).problem k P w).comparison ρ t :=
  (toCylinder e b j hj).comparison h

end SarnakK.PrimeTransfer.MarkWave
