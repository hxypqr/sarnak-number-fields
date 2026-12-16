module

public import SarnakK.RaisingBridgeSliding

/-!
# Local marked sums on freely sliding cubes

An envelope expresses the sum of the local suprema without choosing
a maximizing word. The bound for the full mesh loses only the number
of neighbouring tiles and a fixed power of the annulus width.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw

def SlideBound (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ)
    (f : 𝓞 K → ℂ) (L X : ℝ) (h : ℕ) (δ : ℝ) : Prop :=
  ∃ b : 𝓞 K → ℝ, (∀ z ∈ annulus K L X, 0 ≤ b z ∧
    ∀ w ∈ cutWords e S k h, ‖∑ v : ↥(cube e h), f (z+v.val) * w v‖ ≤ b z) ∧
    ∑ z ∈ annulus K L X, b z ≤ δ * X^dK * h^dK

theorem WaveCost.sum_bound {V : Type} [Fintype V] {U : Set (V → ℂ)}
    {W : V → ℂ} {c b : ℝ} (h : WaveCost U c W)
    (f : V → ℂ) (hb : 0 ≤ b) (ht : ∀ w ∈ U, ‖∑ v, f v * w v‖ ≤ b) :
    ‖∑ v, f v * W v‖ ≤ c * b := by
  induction h with
  | zero => simp
  | atom hw => simpa only [one_mul] using ht _ hw
  | @scale a A r _ ih =>
    have he (v : V) : f v * (r • A) v = (r : ℂ) * (f v * A v) := by
      rw [Pi.smul_apply,Complex.real_smul,mul_left_comm]
    simp only [he,← Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | sub _ _ ih ij =>
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ih ij)
  | increase hh _ ih => exact ih.trans (mul_le_mul_of_nonneg_right hh hb)

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {k h : ℕ} {L Y X δ L' : ℝ}
    {f F : 𝓞 K → ℂ}

def slideLoss (e : Coordinates K) (L : ℝ) : ℝ :=
  L^dK * ((tiles e (1+1)).card : ℝ)

theorem slideLoss_nonneg (e : Coordinates K) (hL : 0 < L) : 0 ≤ slideLoss e L := by
  unfold slideLoss
  positivity

set_option maxHeartbeats 900000 in
theorem SlideBound.sum (hbnd : SlideBound e S (k+2*dK) f L X h δ)
    (hs : AffineStable S) (hh : 0 < h) (hL : 0 < L) (hX : 0 < X)
    (hF : F ∈ cutMesh e S k L' Y h) :
    ‖∑ z ∈ annulus K L X, (∑ v : ↥(cube e h), f (z+v.val) * F (z+v.val)) / normN z‖ ≤
      (h : ℝ)^dK * (slideLoss e L * δ) := by
  obtain ⟨b,hb,hbound⟩ := hbnd
  let c := ((tiles e (1+1)).card : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hd (v : ↥(cube e h)) : (1 : 𝓞 K)*v.val ∈ centredBox e (1*h) := by
    rw [one_mul,one_mul,mem_centredBox,Nat.floor_natCast]
    intro j
    have hu := (mem_cube_coords e _ _).mp v.property j
    omega
  calc
    _ ≤ ∑ z ∈ annulus K L X, c * b z / (X/L)^dK := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [norm_div]
      have hw : WaveCost (cutWords e S (k+2*dK) h) c
          (fun v => F (z+v.val)) := by
        simpa only [one_mul] using sliding_cut_cost hs hh zero_le_one z 1 hd hF
      have hz' : (X/L)^dK ≤ ‖normN z‖ := by
        rw [normN,Complex.norm_natCast]
        exact (annular_mass hL hX hz).1
      exact (div_le_div_of_nonneg_right
        (hw.sum_bound (fun v => f (z+v.val)) (hb z hz).1 (hb z hz).2)
        (norm_nonneg _)).trans (div_le_div_of_nonneg_left
          (mul_nonneg hc (hb z hz).1) (by positivity) hz')
    _ ≤ c * (δ * X^dK * h^dK) / (X/L)^dK := by
      rw [← Finset.sum_div,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hc) (by positivity)
    _ = _ := by
      change _ = (h : ℝ)^dK * (L^dK * c * δ)
      rw [div_pow]
      field_simp

end SarnakK.PrimeTransfer
