module

public import SarnakK.DetectKShort

/-! # Cutting a rational plane by one integral equation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B C : ℕ} {k : I → ℤ}
    {V : Submodule ℝ (I → ℝ)}


def cutCost (r B C : ℕ) := 2*(r*(C*B)*B)+B

def cut (k a : I → ℤ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  (pairing k a:ℝ) • LinearMap.id - (form k).smulRight (row a)

theorem cut_apply (k a : I → ℤ) (x : I → ℝ) :
    cut k a x = (pairing k a:ℝ) • x - form k x • row a := rfl

def eliminate (k a v : I → ℤ) (i : I) := pairing k a*v i-pairing k v*a i

theorem eliminate_row (k a v : I → ℤ) : row (eliminate k a v) = cut k a (row v) := by
  funext i
  rw [cut_apply,← pairing_eq,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  simp only [row,eliminate,Int.cast_sub,Int.cast_mul]

theorem eliminate_bound (hr : Fintype.card I ≤ r) (hk : size C k) {a v : I → ℤ}
    (ha : size B a) (hv : size B v) : size (cutCost r B C) (eliminate k a v) := by
  intro i
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  have h₁ := Nat.mul_le_mul (pairing_bound hr hk ha) (hv i)
  have h₂ := Nat.mul_le_mul (pairing_bound hr hk hv) (ha i)
  unfold cutCost
  omega

theorem plane.cut (h : plane B V) (hr : Fintype.card I ≤ r) (hk : size C k) :
    plane (cutCost r B C) (V ⊓ LinearMap.ker (form k)) := by
  by_cases hk' : V ≤ LinearMap.ker (form k)
  · rw [inf_eq_left.mpr hk']
    exact h.mono (Nat.le_add_left _ _)
  obtain ⟨a,ha,hv,hn⟩ := h.active hk'
  let U := V ⊓ LinearMap.ker (form k)
  let W := Submodule.span ℝ (row '' {v | size (cutCost r B C) v ∧ row v ∈ U})
  have he : Submodule.map (Short.cut k a) V ≤ W := by
    conv_lhs => rw [← h.eq,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨v,hh,rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨eliminate k a v,⟨eliminate_bound hr hk ha hh.1,?_⟩,
      eliminate_row _ _ _⟩
    rw [eliminate_row,cut_apply]
    refine ⟨V.sub_mem (V.smul_mem _ hh.2) (V.smul_mem _ hv),?_⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,pairing_eq,
      mul_comm,sub_self]
  intro x hx
  have h' : Short.cut k a x ∈ W := he ⟨x,hx.1,rfl⟩
  rw [cut_apply,show form k x = 0 from hx.2,zero_smul,sub_zero] at h'
  simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr hn : (pairing k a:ℝ) ≠ 0)] using
    W.smul_mem (pairing k a:ℝ)⁻¹ h'

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
