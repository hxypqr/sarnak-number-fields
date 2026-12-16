module

public import SarnakK.DyadicSupport
public import SarnakK.OuterBox
public import SarnakK.OrdinaryRows

/-!
# One centred container for the prime elements

The container is fixed by the integral coordinates alone. The
constant in its scale can be taken independently of the radius of
the prime ball inside the prescribed archimedean neighbourhood.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter PrimeClasses Frequency
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

def centredSide (R : ℝ) : ℕ := 2 * ⌊R⌋₊

def centredOffset (e : Coordinates K) (R : ℝ) : 𝓞 K :=
  e.symm (fun _ => -(⌊R⌋₊ : ℤ))

def centredBox (e : Coordinates K) : ℝ → Finset (𝓞 K) :=
  translateWindow (fun R => cube e (centredSide R + 1)) (centredOffset e)

theorem mem_centredBox (e : Coordinates K) (R : ℝ) (x : 𝓞 K) :
    x ∈ centredBox e R ↔ ∀ i, (e x i).natAbs ≤ ⌊R⌋₊ := by
  have hc (i) : e (centredOffset e R) i = -(⌊R⌋₊ : ℤ) := by
    unfold centredOffset
    rw [e.apply_symm_apply]
  constructor
  · intro hx i
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have h := (mem_cube_coords e _ _).mp hy i
    rw [map_add,Pi.add_apply,hc]
    unfold centredSide at h
    omega
  · intro hx
    refine Finset.mem_image.mpr ⟨x - centredOffset e R,?_,sub_add_cancel _ _⟩
    apply (mem_cube_coords e _ _).mpr
    intro i
    rw [map_sub,Pi.sub_apply,hc]
    unfold centredSide
    have h := hx i
    omega

theorem centredSide_tendsto : Tendsto centredSide atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b : ℝ)] with x hx
  have hb := Nat.le_floor hx
  unfold centredSide
  omega

theorem annulus_centred (e : Coordinates K) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      annulus K 2 n ⊆ centredBox e ((c * n : ℕ) : ℝ) := by
  obtain ⟨Ω,hΩ,_,hsub⟩ := annulus_cover e 2 (by norm_num)
  obtain ⟨M,hM,hb⟩ := hΩ.exists_pos_norm_le
  obtain ⟨c,hc⟩ := exists_nat_gt M
  refine ⟨c,Nat.cast_pos.mp (hM.trans hc),?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsub,
    eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro x hx
  have hp := hb _ ((mem_region e Ω hΩ hn' x).mp (h hx))
  apply (mem_centredBox e _ _).mpr
  intro i
  have ht : ‖(e x i : ℝ) / (n : ℝ)‖ ≤ M := (pi_norm_le_iff_of_nonneg hM.le).mp hp i
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hn',div_le_iff₀ hn'] at ht
  have ha : |e x i| ≤ (c : ℤ) * (n : ℤ) := by
    exact_mod_cast ht.trans (mul_le_mul_of_nonneg_right hc.le hn'.le)
  rw [Nat.floor_natCast]
  rw [← Nat.cast_mul] at ha
  obtain ⟨hlo,hhi⟩ := abs_le.mp ha
  omega

theorem dyadic_centred (e : Coordinates K) :
    ∃ c : ℕ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ p : 𝓞 K,
      (n : ℝ)⁻¹ • arch K p ∈ dyadicWindow K → p ∈ centredBox e ((c * n : ℕ) : ℝ) := by
  obtain ⟨c,hc,h⟩ := annulus_centred e
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with n hn hn' p hp
  exact hn (mem_annulus.mpr (scaled_arch_bounds hn' hp))

end SarnakK.PrimeTransfer
