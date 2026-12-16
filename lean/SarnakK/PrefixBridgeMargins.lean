module

public import SarnakK.PrefixBridgeSlice

/-!
# Margins for the two final entropy slices

The same margins work before and after adjoining the suffix.
The upper window has an extra factor N in its time radius and
an extra factor N to the degree in its number of sites.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw

def prefixMargin (C D : ℝ) : ℝ := 8 * C * D

def prefixSites (d : ℕ) (C D W : ℝ) : ℝ := (W / prefixMargin C D)^d

def prefixTimeCost (d : ℕ) (B R : ℝ) : ℝ := 4 * (R/B)^d

def prefixSiteCost (d : ℕ) (C D : ℝ) : ℝ := 2 * (3 * prefixMargin C D)^d

variable {d : ℕ} {B R T W C D k q r L Y v A : ℝ}

theorem prefix_time_margin (hd : 0 < d)
    (hB : 0 < B) (hT : 0 < T) (hC : 0 < C) (hD : 0 < D)
    (hk : 0 ≤ k) (hv : 0 < v) (hA : 1 ≤ A)
    (hR : 2 * C * B * D * A ≤ R) (hr : T * R / 2 ≤ r)
    (h : k^d ≤ D^d * (A * (T^d * v^d))) :
    C * (B*k) ≤ v*r := by
  have ha : A ≤ A^d := le_self_pow₀ hA hd.ne'
  have hu : k ≤ D * (A * (T * v)) := by
    apply (pow_le_pow_iff_left₀ hk (by positivity) hd.ne').mp
    rw [mul_pow,mul_pow,mul_pow]
    exact h.trans (by gcongr)
  calc
    _ ≤ C * (B * (D * (A * (T*v)))) := by gcongr
    _ = v * (T * (2*C*B*D*A) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR hT.le) (by norm_num)).trans hr)
      hv.le

theorem prefix_site_margin (hd : 0 < d)
    (hC : 0 < C) (hD : 0 < D) (hW : 4 ≤ W) (hL : W/2 ≤ L)
    (hq : 0 ≤ q) (hv : 0 < v)
    (h : q^d ≤ 2^d * (prefixSites d C D W * v^d)) :
    C * (D*q) ≤ v * (L-1) := by
  have hm : 0 < prefixMargin C D := by unfold prefixMargin; positivity
  have hW' : 0 < W := by linarith
  have hu : q ≤ 2 * ((W / prefixMargin C D) * v) := by
    apply (pow_le_pow_iff_left₀ hq (by positivity) hd.ne').mp
    rw [mul_pow,mul_pow]
    exact h
  calc
    _ ≤ C * (D * (2 * ((W / prefixMargin C D) * v))) := by gcongr
    _ = v * (W/4) := by unfold prefixMargin; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hv.le

theorem prefix_slice_time_cost (hB : 0 < B) (hT : 0 < T) (hR : 0 < R)
    (hr : 0 < r) (hY : 0 ≤ Y) (hu : r ≤ T * R)
    (hk : 3/4 * T^d * Y ≤ k^d) :
    (2*Y) * (2*r)^d ≤ prefixTimeCost d B R * ((2*B)^d * k^d) := by
  unfold prefixTimeCost
  calc
    _ ≤ (2*Y) * (2*(T*R))^d := by gcongr
    _ ≤ (3*Y) * (2*(T*R))^d := by gcongr; norm_num
    _ = 4 * (R/B)^d * ((2*B)^d * (3/4*T^d*Y)) := by
      rw [mul_pow,mul_pow,div_pow,mul_pow]
      field_simp
    _ ≤ _ := by gcongr

theorem prefix_slice_site_cost (hC : 0 < C) (hD : 0 < D)
    (hW : 1 ≤ W) (hY : 0 ≤ Y) (hL : 0 ≤ L) (hu : L ≤ W) :
    2*Y * (2*L+1)^d ≤ prefixSiteCost d C D * (prefixSites d C D W * Y) := by
  have hm : 0 < prefixMargin C D := by unfold prefixMargin; positivity
  calc
    _ ≤ 2*Y * (3*W)^d := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)
    _ = _ := by
      unfold prefixSiteCost prefixSites
      rw [mul_pow,mul_pow,div_pow]
      field_simp

end SarnakK.OrdinaryLaw
