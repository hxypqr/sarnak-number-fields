module

public import SarnakK.PrefixBridgeBalance

/-!
# Integer radii for product scales

Rounding the degree root down loses less than one third in volume
for all sufficiently large product scales. An arbitrary prescribed
lower bound on the radius may be enforced at the same time.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter

def prefixRadius (d : ℕ) (X : ℝ) : ℕ := ⌊X ^ ((d : ℝ)⁻¹)⌋₊

theorem prefix_radius_ge {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ X : ℝ, a ≤ X →
      M ≤ prefixRadius d X ∧ (prefixRadius d X : ℝ)^d ≤ X ∧
        X ≤ 4/3 * (prefixRadius d X : ℝ)^d := by
  let r := (4/3 : ℝ) ^ ((d : ℝ)⁻¹)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr' : r ^ d = 4/3 := Real.rpow_inv_natCast_pow (by norm_num) hd.ne'
  let b : ℝ := M + 1/(r-1) + 1
  have hs : 0 < r-1 := sub_pos.mpr hr
  have hb : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  refine ⟨b^d,one_le_pow₀ hb,fun X hX => ?_⟩
  have hx := (one_le_pow₀ (n := d) hb).trans hX
  let x := X ^ ((d : ℝ)⁻¹)
  have hxp : 0 ≤ x := by unfold x; positivity
  have hxe : x ^ d = X := Real.rpow_inv_natCast_pow (zero_le_one.trans hx) hd.ne'
  have hxb : b ≤ x := (pow_le_pow_iff_left₀ (zero_le_one.trans hb) hxp hd.ne').mp
    (hX.trans hxe.ge)
  have hf : x < (prefixRadius d X : ℝ) + 1 := Nat.lt_floor_add_one x
  have h₁ : 1/(r-1) ≤ prefixRadius d X := by
    unfold b at hxb
    linarith only [hxb,hf,Nat.cast_nonneg (α := ℝ) M]
  have h₂ : (M : ℝ) ≤ prefixRadius d X := by
    unfold b at hxb
    linarith only [hxb,hf,show (0 : ℝ) ≤ 1/(r-1) by positivity]
  have ht : x ≤ r * prefixRadius d X := by
    linarith only [hf,(div_le_iff₀ hs).mp h₁]
  refine ⟨Nat.cast_le.mp h₂,?_,?_⟩
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hxp) d).trans hxe.le
  · rw [← hr',← mul_pow]
    exact hxe.ge.trans (pow_le_pow_left₀ hxp ht d)

theorem prefix_radius {d : ℕ} (hd : 0 < d) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ X : ℝ, a ≤ X →
      0 < prefixRadius d X ∧ (prefixRadius d X : ℝ)^d ≤ X ∧
        X ≤ 4/3 * (prefixRadius d X : ℝ)^d :=
  prefix_radius_ge hd 1

theorem prefixRadius_tendsto {d : ℕ} (hd : 0 < d) : Tendsto (prefixRadius d) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨a,_,h⟩ := prefix_radius_ge hd M
  exact (eventually_ge_atTop a).mono fun X hX => (h X hX).1

end SarnakK.OrdinaryLaw
