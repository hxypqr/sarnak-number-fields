module

public import SarnakK.MarkWaveCentralEstimate

/-!
# Right-invariant flag metrics and central coordinate estimates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke Interpolation OrdinaryLaw LiftScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s M u L Q : ℕ} {U : Flag e S (d+1) k s}

namespace Arithmetic

def data (h : U.Arithmetic) (hk : k ≤ M) : U.space.CentralData s M where
  positive := h.degree_pos
  bound := U.grade_bound
  law := h.law.mono le_rfl hk
  lattice := by
    obtain ⟨m,hm,hp,hL⟩ := h.lattice
    exact ⟨m,hm.trans hk,hp,hL⟩
  Z := U.line
  j := Sum.inr (Fin.last d)
  axis t i := by
    rcases i with i|i
    · rw [ite_eq_right (show Sum.inl i ≠ Sum.inr (Fin.last d) from Sum.inl_ne_inr)]
      change (U.coord (U.z _ t)).1 i = 0
      rw [U.entry]
      exact congrFun h.law.zero (.inl i)
    refine Eq.trans (show _ = (U.coord (U.z (Fin.last d) t)).2 i from rfl) ?_
    rw [U.entry]
    simp only [Pi.single_apply]
    split_ifs with hi hh hh
    · rfl
    · exact (hh (congrArg Sum.inr hi)).elim
    · exact (hi (Sum.inr.inj hh)).elim
    · rfl

variable [IsIsometricSMul Gᵐᵒᵖ G] {g ε : 𝓞 K → G}

theorem dist_coord (h : U.Arithmetic) (x y : G) :
    dist x y ≤ (k:ℝ) * ‖U.space.coord (x*y⁻¹)‖ := by
  refine le_trans (le_of_eq ?_) (h.size _)
  rw [dist_comm (1:G),← dist_mul_right (x*y⁻¹) 1 y,inv_mul_cancel_right,one_mul]

theorem step_smooth (h : U.Arithmetic) (hε : U.space.smoothSteps L Q ε) (hb : k*Q ≤ M) :
    PositiveSmooth e L M ε := by
  intro t ht j hj
  refine (h.dist_coord _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hε t ht j hj) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)

theorem signal (h : U.Arithmetic) (hk : k ≤ M) (hu : 0 < u)
    (hg : S.Signal e U.line L (shiftCost k s k) u g)
    (ht : height u ≤ M) (hG : gain u ≤ M) (hc : u*shiftCost k s k*k ≤ M) :
    ∃ ψ m, PolynomialSpace.CentralSignal (h.data hk) L g ψ m := by
  obtain ⟨hp,h₀,m,ψ,hm,hb,hψ,he⟩ := hg
  refine ⟨ψ,m,hp,h₀,hm,hb.le.trans (by exact_mod_cast ht),hψ.unit,hψ.lattice,hψ.character,?_,?_⟩
  · intro x y
    refine (hψ.lip x y).trans ((mul_le_mul_of_nonneg_left (h.dist_coord x y)
      (Nat.cast_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)
  have hh := one_div_le_one_div_of_le (by exact_mod_cast gain_pos hu : 0 < (gain u:ℝ))
    (by exact_mod_cast hG : (gain u:ℝ) ≤ M)
  rw [one_div,one_div] at hh
  exact hh.trans he.le

end Arithmetic
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
