module

public import SarnakK.RealizeKPairFactor

/-!
# Smooth positive increments after restoring the initial point
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open NumberField Malcev Lifting OrdinaryLaw Interpolation
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D b L : ℕ} {j : Fin p.dim}
    {a z x y : M.G × M.G}

theorem pair_conjugation (h : NilSize M s D)
    (ha : ‖M.law.coord a.1‖ ≤ 1) (hb : ‖M.law.coord a.2‖ ≤ 1)
    (hx : ‖(square e M s).coord x‖ ≤ 1) :
    ‖(square e M s).coord (a*x*a⁻¹)‖ ≤
      conjugateCost p.dim s D * ‖(square e M s).coord x‖ := by
  have h₁ := (space e M s).pair_first x
  have h₂ := (space e M s).pair_second x
  exact pair_norm
    ((law_conjugation h le_rfl ha (x := x.1) (h₁.trans hx)).trans
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)))
    ((law_conjugation h le_rfl hb (x := x.2) (h₂.trans hx)).trans
      (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))

theorem restore_smooth (h : NilSize M s D) (hd : 2 ≤ D)
    (hs : s+1 ≤ D) (hr : (s+1)^(p.dim+p.dim) ≤ D)
    (ha : ‖M.law.coord a.1‖ ≤ 1) (hb : ‖M.law.coord a.2‖ ≤ 1)
    {ε : 𝓞 K → M.G × M.G} (hε : (square e M s).smoothSteps L (D^b) ε) (hl : D^b ≤ L) :
    (square e M s).smoothSteps L (D^(pairPower s+b)) (fun t => a*ε t) := by
  have hd' : 0 < D := by omega
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr ((pow_pos hd' b).trans_le hl)
  have hcost : conjugateCost p.dim s D ≤ D^pairPower s :=
    ((Nat.le_mul_of_pos_left _ hd').trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans
      (cost hd hs hr)
  intro t ht i hi
  have he := hε t ht i hi
  have hu := he.trans ((div_le_one hL).mpr (Nat.cast_le.mpr hl))
  rw [mul_inv_rev,← mul_assoc,mul_assoc a (ε _)]
  refine (pair_conjugation h ha hb hu).trans
    ((mul_le_mul (Nat.cast_le.mpr hcost) he (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [← mul_div_assoc,← Nat.cast_mul,← pow_add]

end SarnakK.PrimeTransfer.MarkWave.NilPair
