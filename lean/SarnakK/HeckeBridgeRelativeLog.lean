module

public import SarnakK.HeckeBridgeLogConstruction

/-!
# Logarithmic differentials on the base group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable {b j l m : ℕ}

def logPoint (F : Flag e S d k s) (a : B) : F.I → ℝ :=
  if ha : a ∈ S.φ.range then F.principalLog (Classical.choose ha) else 0

theorem logPoint_map (F : Flag e S d k s) (a : G) :
    F.logPoint (S.φ a) = F.principalLog a := by
  have ha : S.φ a ∈ S.φ.range := ⟨a,rfl⟩
  rw [logPoint,dite_eq_left ha]
  exact principal_log (Classical.choose_spec ha) F

def zeroExtend (F : Flag e S d k s) (v : F.I → ℝ) : F.space.I → ℝ := Sum.elim v 0

namespace Arithmetic
variable {a a' c c' : B}

def exponential (h : F.Arithmetic) (v : F.I → ℝ) := h.logEquiv.symm (F.zeroExtend v)

theorem log_exp (h : F.Arithmetic) (v : F.I → ℝ) :
    F.logarithm (h.exponential v) = F.zeroExtend v :=
  h.logEquiv.apply_symm_apply _

theorem principal_exp (h : F.Arithmetic) (v : F.I → ℝ) :
    F.principalLog (h.exponential v) = v :=
  funext fun i => congrFun (h.log_exp v) (.inl i)

theorem exp_log (h : F.Arithmetic) (ha : a ∈ S.φ.range) :
    S.φ (h.exponential (F.logPoint a)) = a := by
  obtain ⟨a,rfl⟩ := ha
  apply h.log_base
  rw [h.principal_exp,F.logPoint_map]

theorem logPoint_one (h : F.Arithmetic) : F.logPoint 1 = 0 := by
  rw [← map_one S.φ,F.logPoint_map]
  exact funext fun i => congrFun (logarithm_zero h) (.inl i)

theorem agree_exp (h : F.Arithmetic)
    (hx : ∀ i, F.baseWeight i < m → F.logPoint a i = F.logPoint a' i) :
    F.Agree m (h.exponential (F.logPoint a)) (h.exponential (F.logPoint a')) := by
  apply h.agree_of_log
  rw [h.log_exp,h.log_exp]
  rintro (i|i) hi
  · exact hx i hi
  rfl

theorem logPoint_change (h : F.Arithmetic)
    (ha : a ∈ S.φ.range) (ha' : a' ∈ S.φ.range)
    (hc : c ∈ S.φ.range) (hc' : c' ∈ S.φ.range)
    (hx : ∀ i, F.baseWeight i < m → F.logPoint a i = F.logPoint a' i)
    (hy : ∀ i, F.baseWeight i < m → F.logPoint c i = F.logPoint c' i)
    {i : F.I} (hi : F.baseWeight i ≤ m) :
    F.logPoint (a*c) i - F.logPoint (a'*c') i =
      F.logPoint a i - F.logPoint a' i + (F.logPoint c i - F.logPoint c' i) := by
  have h₁ := h.agree_exp hx
  have h₂ := h.agree_exp hy
  have hi' : F.space.degree (.inl i) ≤ m := hi
  have hm := h.log_change (h.mul_agree h₁ h₂) hi'
  rw [h.change h₁ h₂ hi',← h.log_change h₁ hi',← h.log_change h₂ hi'] at hm
  have he (w : G) : F.logarithm w (.inl i) = F.principalLog w i := rfl
  simp only [he,← logPoint_map,map_mul,h.exp_log ha,h.exp_log ha',
    h.exp_log hc,h.exp_log hc'] at hm
  exact hm

theorem logPoint_inv (h : F.Arithmetic) (ha : a ∈ S.φ.range) (ha' : a' ∈ S.φ.range)
    (hx : ∀ i, F.baseWeight i < m → F.logPoint a i = F.logPoint a' i) :
    ∀ i, F.baseWeight i < m → F.logPoint a⁻¹ i = F.logPoint a'⁻¹ i := by
  induction m with
  | zero => exact fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ m ih =>
    intro i hi
    have hy := fun l (hl : F.baseWeight l < m) => hx l (Nat.lt_succ_of_lt hl)
    have he := h.logPoint_change ha ha' (S.φ.range.inv_mem ha) (S.φ.range.inv_mem ha')
      hy (ih hy) (Nat.le_of_lt_succ hi)
    rw [mul_inv_cancel,mul_inv_cancel,hx _ hi,sub_self,sub_self,zero_add] at he
    exact sub_eq_zero.mp he.symm

end Arithmetic
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
