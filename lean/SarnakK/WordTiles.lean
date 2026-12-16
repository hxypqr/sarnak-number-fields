module

public import SarnakK.BallEnclosure

/-!
# Tile a fixed enlargement by translates of the original word

Euclidean division in each coordinate is used also for negative
sites. The set of possible addresses is independent of the length.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)

def address (P : ℕ) (x : 𝓞 K) : 𝓞 K :=
  e.symm fun i => e x i / (P : ℤ)

def position (P : ℕ) (x : 𝓞 K) : 𝓞 K := x - P • address e P x

def tiles (M : ℝ) : Finset (𝓞 K) := centredBox e (⌈M⌉₊ : ℝ)

theorem tile_reassemble (P : ℕ) (x : 𝓞 K) :
    position e P x + P • address e P x = x := sub_add_cancel _ _

theorem tile_position {P : ℕ} (hP : 0 < P) (x : 𝓞 K) :
    position e P x ∈ cube e P := by
  have hp : (0 : ℤ) < P := by exact_mod_cast hP
  rw [mem_cube_coords]
  intro i
  simp only [position,address,map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,
    AddEquiv.apply_symm_apply]
  rw [nsmul_eq_mul]
  have he := Int.emod_add_mul_ediv (e x i) (P : ℤ)
  have h₁ := Int.emod_nonneg (e x i) hp.ne'
  have h₂ := Int.emod_lt_of_pos (e x i) hp
  omega

theorem tile_address {P : ℕ} (hP : 0 < P) {M : ℝ} (hm : 0 ≤ M)
    {x : 𝓞 K} (hx : x ∈ centredBox e (M*P)) : address e P x ∈ tiles e M := by
  have hp : (0 : ℤ) < P := by exact_mod_cast hP
  rw [tiles,mem_centredBox,Nat.floor_natCast]
  intro i
  have h₁ := (mem_centredBox e _ _).mp hx i
  have h₂ := (Nat.le_floor_iff (mul_nonneg hm (Nat.cast_nonneg P))).mp h₁
  have h₃ : |e x i| ≤ (⌈M⌉₊ : ℤ) * P := by
    have h₄ : |(e x i : ℝ)| ≤ (⌈M⌉₊ : ℝ) * P := by
      simpa using
        h₂.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil M) (Nat.cast_nonneg P))
    exact_mod_cast h₄
  obtain ⟨hl,hu⟩ := abs_le.mp h₃
  have hlo : -(⌈M⌉₊ : ℤ) ≤ e x i / (P : ℤ) :=
    (Int.le_ediv_iff_mul_le hp).mpr (by rwa [neg_mul])
  have hup : e x i / (P : ℤ) < (⌈M⌉₊ : ℤ) + 1 :=
    (Int.ediv_lt_iff_lt_mul hp).mpr (by rw [add_mul,one_mul]; omega)
  rw [address,AddEquiv.apply_symm_apply]
  omega

end SarnakK.OrdinaryLaw
