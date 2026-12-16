module

public import SarnakK.HeckeBridgeJetRecurrence
public import SarnakK.RowSignClasses
public import SarnakK.RowSignApplication

/-! # A uniform upper bound for the Mangoldt moment of full cubes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Recurrence
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "dK" => Module.finrank ℚ K

open PrimeClasses LocalFactor KaiForms

local instance countingRing {w : ℕ} (p : Small w) : Fintype (ModRing K p.val) :=
  @Fintype.ofFinite _ (modRing_finite K (small_prime p).pos)

theorem weighted_cubes (hk : QuantitativeKai e) (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ R : ℝ, 2^i ≤ R →
      (∑ x ∈ cubesIn (centredBox e R) m,
        ∏ v, principalMangoldt (cubeVertex (centredBox e R) m x v)) ≤
          C * ((centredBox e R).card:ℝ)^(m+1) := by
  obtain ⟨A,hA,h⟩ := hk.classes m hm
  let S : Finset (Finset (Fin m)) := Finset.univ
  let bound (a : Residues K 2 m) := A + 2 * |classMain K S a|
  have hn : 0 ≤ ∑ a, bound a := Finset.sum_nonneg (fun _ _ => by unfold bound; positivity)
  refine ⟨(∑ a, bound a)+1,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (classModulus 2),eventually_ge_atTop 1] with i hi hw hp
  intro R hR
  obtain ⟨hv,hc⟩ := hi R hR 2 le_rfl hw
  let B := centredBox e R
  have h₁ (a : Residues K 2 m) : primeClassMoment K B S a ≤ bound a := by
    have hx := (le_abs_self _).trans (hc S a)
    have he : (i:ℝ)⁻¹ * A ≤ A := mul_le_of_le_one_left hA.le
      (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
    have hy : volumeRatio e m R * classMain K S a ≤ 2 * |classMain K S a| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    unfold bound B
    linarith
  have h₂ : (∑ x ∈ cubesIn B m, ∏ v, principalMangoldt (cubeVertex B m x v)) /
      (cubesIn B m).card ≤ ∑ a, bound a := by
    have h' := decompose K B 2 S
    simp only [mixedCubeMoment,S,Finset.compl_univ,Finset.prod_empty,Finset.card_empty,pow_zero,
      factor,Finset.prod_const_one,mul_one] at h'
    rw [h']
    exact Finset.sum_le_sum fun a _ => h₁ a
  have hB : B.Nonempty := Finset.card_pos.mp (by unfold B; rw [centredBox_card]; positivity)
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr (cubesIn_nonempty hB m))
  have hcard : ((cubesIn B m).card : ℝ) ≤ (B.card:ℝ)^(m+1) := by
    have h' := Finset.card_le_univ (cubesIn B m)
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← pow_succ'] at h'
    exact_mod_cast h'
  exact ((div_le_iff₀ hpos).mp h₂).trans
    (mul_le_mul (by linarith) hcard hpos.le (by positivity))

end Recurrence
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport