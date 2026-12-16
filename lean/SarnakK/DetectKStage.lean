module

public import SarnakK.DetectKMove

/-! # The invariant for descent by horizontal characters -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


structure Stage (A : X.CentralData s M) (L B : ℕ) (g : 𝓞 K → X.G) where
  U : Slice A
  short : plane B U.V
  ε : 𝓞 K → X.G
  f : 𝓞 K → X.G
  γ : 𝓞 K → X.G
  left : ε ∈ X.paths
  main : f ∈ X.paths
  right : γ ∈ X.paths
  left_zero : ε 0 = 1
  main_zero : f 0 = 1
  right_zero : γ 0 = 1
  smooth : Smooth X L B ε
  periodic : PeriodicPath X B γ
  member : ∀ t, f t ∈ U.H
  recover : ∀ t, g t = ε t * f t * γ t

namespace Stage

def start (A : X.CentralData s M) (hb : 0 < B) (L : ℕ) (hg : g ∈ X.paths) (h₀ : g 0 = 1) :
    Stage A L B g where
  U := Slice.whole A
  short := Short.top _ hb
  ε := 1
  f := g
  γ := 1
  left := X.paths.one_mem
  main := hg
  right := X.paths.one_mem
  left_zero := rfl
  main_zero := h₀
  right_zero := rfl
  smooth := Smooth.one _ A.law.zero L _
  periodic := PeriodicPath.one X A.law.zero hb
  member _ := Subgroup.mem_top _
  recover _ := by simp

variable (T : Stage A L B g)

def enlarge (hb : B ≤ P) : Stage A L P g where
  U := T.U
  short := T.short.mono hb
  ε := T.ε
  f := T.f
  γ := T.γ
  left := T.left
  main := T.main
  right := T.right
  left_zero := T.left_zero
  main_zero := T.main_zero
  right_zero := T.right_zero
  smooth := T.smooth.mono hb
  periodic := T.periodic.mono hb
  member := T.member
  recover := T.recover

theorem terminal (h : Control A B) (hT : ∀ t, A.Z.z t ∈ T.U.H → t = 0) :
    factors A L (B^terminalCost s) g := by
  have hb : B ≤ B^terminalCost s := Nat.le_self_pow (by unfold terminalCost; omega) _
  have hp := (T.short.mono hb).height (h.pos.trans_le hb)
  rw [← T.U.range] at hp
  exact ⟨T.U.H,hT,hp,T.ε,T.left,T.f,T.main,T.γ,T.right,T.left_zero,T.main_zero,T.right_zero,
    T.smooth.steps h,(T.periodic.mono hb).positive,T.member,T.recover⟩

theorem central (hT : ¬∀ t, A.Z.z t ∈ T.U.H → t = 0) : ∀ t, A.Z.z t ∈ T.U.H := by
  push Not at hT
  obtain ⟨u,hu,hu'⟩ := hT
  rw [T.U.mem,A.log_axis] at hu
  intro t
  rw [T.U.mem,A.log_axis]
  simpa only [smul_smul,div_mul_cancel₀ _ hu'] using T.U.V.smul_mem (t/u) hu

end Stage
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
