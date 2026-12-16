module

public import SarnakK.PlaneKLieEnvelope
public import SarnakK.MixedKKaiCutoff

/-!
# Nilsequence complexity at logarithmic precision

The dimension and the logarithm of the height from the interval inverse
theorem are eventually smaller than any fixed positive power of log N.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai
open Filter Topology Hecke.CoordinateInverse
open scoped Classical

theorem lie_room (c B : ℕ) (hB : 0 < B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
                       let δ := (L^B)⁻¹
                       0 < δ ∧ δ < 1/2 ∧ Lie.cutoff δ ^ c ≤ L^ρ ∧
                         (Lie.cap c δ:ℝ) < Real.exp (L^ρ) := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (c:ℝ) hρ).const_mul_left
    ((B:ℝ)^c)).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [logN_tendsto.eventually hsmall,logN_tendsto.eventually
    (eventually_gt_atTop 2),logN_tendsto.eventually (Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.exp (Real.exp 1)))),logN_tendsto.eventually
    ((tendsto_rpow_atTop hρ).eventually (eventually_ge_atTop 2))] with N hs hL ht hp
  let L := Real.log (N:ℝ)
  let δ := (L^B)⁻¹
  change 2 < L at hL
  change Real.exp (Real.exp 1) ≤ Real.log L at ht
  change 2 ≤ L^ρ at hp
  have hl : 0 < L := by linarith
  have hl' : 1 ≤ L := by linarith
  have hd : δ < 1/2 := by
    unfold δ
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (hL.trans_le (le_self_pow₀ hl' hB.ne'))
  have hcut : Lie.cutoff δ = (B:ℝ)*Real.log L := by
    unfold Lie.cutoff δ
    rw [inv_inv,Real.log_pow]
    exact max_eq_left (ht.trans (le_mul_of_one_le_left (Real.log_nonneg hl')
      (by exact_mod_cast hB)))
  have hx : Lie.cutoff δ ^ c ≤ 1/2 * L ^ ρ := by
    rw [hcut,mul_pow]
    simpa only [show Real.log (N:ℝ) = L from rfl,Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hl ρ)]
      using (le_trans (le_abs_self _) hs)
  refine ⟨inv_pos.mpr (pow_pos hl _),hd,by linarith only [hx,hp],?_⟩
  have hn := pow_nonneg (Lie.cutoff_pos δ).le c
  have he := Real.exp_le_exp.mpr (show Lie.cutoff δ^c + 1 ≤ L^ρ by linarith only [hx,hp])
  have ha := Real.one_le_exp hn
  rw [Real.exp_add] at he
  exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).trans_le
    (le_trans (by nlinarith [Real.add_one_le_exp 1]) he)

end SarnakK.PrimeClasses.Kai
