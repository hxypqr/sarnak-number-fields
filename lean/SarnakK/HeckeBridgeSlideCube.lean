module

public import SarnakK.HeckeBridgeStrip
public import SarnakK.HeckeBridgeSlide
public import SarnakK.HeckeBridgeProjection
public import SarnakK.MarkWaveAllowed

/-!
# A frozen vertical character on a full cube in a residue slice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

open Vertical

theorem slide_mod (p x t : 𝓞 K) (q : ℕ) :
    reduceMod K q (x + p*(q • t)) = reduceMod K q x := by
  have hm : reduceMod K q (q:𝓞 K) = 0 := class_prime (q:𝓞 K)
  rw [nsmul_eq_mul,map_add,map_mul,map_mul,hm,zero_mul,mul_zero,add_zero]

theorem slide_norm (hN : 0 < N) (hs : 0 < H)
    (hn : ‖timeMul e p‖ * ((H * spacing dK q L:ℕ):ℝ) ≤ N)
    (x : 𝓞 K) {t : 𝓞 K} (ht : t ∈ cube e L) :
    ‖pt e N (x+p*(q • t)) - pt e N x‖ ≤ (H:ℝ)⁻¹ := by
  have he (y : 𝓞 K) : pt e N y = (N:ℝ)⁻¹ • rawTime e y := by
    funext j
    change (e y j:ℝ) / N = (N:ℝ)⁻¹ * (e y j:ℝ)
    rw [div_eq_inv_mul]
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs' : (0:ℝ) < H := by exact_mod_cast hs
  have hd : 0 < dK := Module.finrank_pos
  have hb : q*L ≤ spacing dK q L := by
    have h := Nat.le_mul_of_pos_left (q*L) hd
    rw [← mul_assoc] at h
    unfold spacing
    omega
  rw [he,he,map_add,smul_add,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hN'.le),inv_mul_le_iff₀ hN',← div_eq_mul_inv,
    le_div_iff₀ hs',← timeMul_raw]
  have ht' : ‖rawTime e (q • t)‖ ≤ (spacing dK q L:ℝ) := by
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (cube_raw e ht) (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hb)
  have hh := ((timeMul e p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ht' (norm_nonneg _))
  rw [Nat.cast_mul,mul_comm (H:ℝ),← mul_assoc] at hn
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans hn

variable {P : Finset (𝓞 K)} {d : ↥P} {r : PrimeAlphabet P d}
local notation "W" => Slice (cubeClasses e P N) d r

def FullCube (e : Coordinates K) (P : Finset (𝓞 K)) (N : ℕ)
    (d : ↥P) (r : PrimeAlphabet P d) (q L : ℕ) (x : Slice (cubeClasses e P N) d r)
    (T : ↥(cube e L) → Slice (cubeClasses e P N) d r) : Prop :=
  ∀ t, (T t).val.val = x.val.val + d.val*(q • t.val)

theorem FullCube.shift {x : W} {T : ↥(cube e L) → W} (h : FullCube e P N d r q L x T)
    (hp : d.val ≠ 0) (t : ↥(cube e L)) :
    sliceShift P (cubePoints e N) d r (T t) =
      sliceShift P (cubePoints e N) d r x + q • t.val := by
  let a := rowOrigin (cubePoints e N) d.val r
  obtain ⟨w,hw,hw'⟩ := rowOrigin_exists (cubePoints e N) d.val r x.property
  have hm : d.val ∣ x.val.val - a := by
    unfold a
    rw [hw]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
      (show latticeClass d.val x.val.val = _ from x.property.trans hw'.symm))
  obtain ⟨b,hb⟩ := hm
  change quotient d.val ((T t).val.val - a) = quotient d.val (x.val.val - a) + _
  rw [h t,show x.val.val + d.val*(q • t.val) - a = d.val*(b + q • t.val) by
    rw [mul_add,← hb]; abel,hb,quotient_mul hp,quotient_mul hp]

end SarnakK.PrimeTransfer.MarkWave
