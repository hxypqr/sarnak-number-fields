module

public import SarnakK.DetectKSlice

/-! # A highest-weight correction direction for a subgroup character -/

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


theorem log_span (s : ℕ) (hg : g ∈ X.paths) (i : X.I) :
    (Terms.monomials e (X.degree i)).Spans (fun t => X.lieCoord s (g t) i) := by
  unfold lieCoord Interpolation.blend
  apply Terms.Spans.sums (f := fun n t => X.coord (g t^(n+1)) i *
    (Interpolation.gridWeight s 1 n:ℝ))
  intro n _
  have ht := (X.graded _).mp (X.paths.pow_mem hg (n+1)) i
  simpa only [Pi.pow_apply,mul_comm] using ht.scalar (Interpolation.gridWeight s 1 n:ℝ)

theorem log_level (A : X.CentralData s M) (d : ℕ) (x : X.G) :
    starts X.degree d (X.lieCoord s x) ↔ x ∈ A.layer d := by
  have h := A.change_log.level d (X.coord x)
  rwa [logMap,Equiv.symm_apply_apply] at h

structure Direction (U : Slice A) (k : X.I → ℤ) (d B : ℕ) where
  a : X.I → ℤ
  bounded : Short.size B a
  member : Short.row a ∈ U.V
  weight : starts X.degree d (Short.row a)
  active : pairing k a ≠ 0

variable {U : Slice A}

theorem Slice.Character.direction (h : U.Character k) (hv : plane B U.V)
    (hr : Fintype.card X.I ≤ r) (hb : 2 ≤ B)
    (hg : g ∈ X.paths) (hu : ∀ t, g t ∈ U.H) :
    ∃ d, 0 < d ∧ d ≤ s ∧ Nonempty (Direction U k d (B^((r+5)^r))) ∧
      (Terms.monomials e d).Spans (fun t => χ A k (g t)) := by
  have hs := (A.positive A.j).trans_le (A.bound _)
  obtain ⟨d,hd,hd',h₁,a,ha,hm,hw,hk⟩ := hv.weight hr hb A.positive hs h.nonzero
  exact ⟨d,hd,hd',⟨⟨a,ha,hm,hw,hk⟩⟩,Short.degree (u := fun t => X.lieCoord s (g t))
    (log_span _ hg) (fun t => (U.mem _).mp (hu t)) A.bound h₁⟩

namespace Direction

variable (D : Direction U k d B)

def point := A.logarithm.symm (Short.row D.a)

theorem log_point : X.lieCoord s D.point = Short.row D.a := by
  rw [point,← A.log_eq,Equiv.apply_symm_apply]

theorem flow_member (t : ℝ) : A.flow D.point t ∈ U.H := by
  rw [U.mem,A.lie_flow,D.log_point]
  exact U.V.smul_mem _ D.member

theorem flow_weight (t : ℝ) : A.flow D.point t ∈ A.layer d := by
  rw [← log_level,A.lie_flow,D.log_point]
  intro i hi
  rw [Pi.smul_apply,D.weight i hi,smul_zero]

theorem eval (t : ℝ) : χ A k (A.flow D.point t) = pairing k D.a*t := by
  rw [χ,A.lie_flow,D.log_point,map_smul,smul_eq_mul,pairing_eq,mul_comm]

end Direction
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
