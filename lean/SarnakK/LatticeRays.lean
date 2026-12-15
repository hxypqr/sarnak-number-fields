module

public import SarnakK.IntegralForms

/-!
# Short interpolation rays through a principal sublattice

Round the integral coordinates of a point down to multiples of r.
If a divides r, the resulting base and every r-th point along the ray
lie in aR. The original point is at parameter one on the same ray.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms

variable {R : Type} [CommRing R] {ι : Type}

def coordBox (b : Module.Basis ι ℤ R) (c : R) (H : ℤ) (x : R) : Prop :=
  ∀ i, |b.repr x i - b.repr c i| ≤ H

/-- Euclidean division works on the negative side of the box as well. -/
theorem rounded_multiple [Fintype ι] {r : ℕ} (hr : 0 < r)
    (b : Module.Basis ι ℤ R) (x : R) :
    ∃ z : R, (r : R) ∣ z ∧ ∀ i, |b.repr x i - b.repr z i| < (r : ℤ) := by
  let q : ι → ℤ := fun i => b.equivFun x i / (r : ℤ)
  let w := b.equivFun.symm q
  have hw : b.equivFun w = q := b.equivFun.apply_symm_apply q
  refine ⟨r • w,⟨w,by rw [nsmul_eq_mul]⟩,?_⟩
  intro i
  change |b.equivFun x i - b.equivFun (r • w) i| < (r : ℤ)
  rw [map_nsmul, hw, Pi.smul_apply, nsmul_eq_mul]
  let u := b.equivFun x i
  change |u - (r : ℤ) * (u / (r : ℤ))| < (r : ℤ)
  have hr' : (0 : ℤ) < r := Int.ofNat_lt.mpr hr
  rw [← Int.emod_def, abs_of_nonneg (Int.emod_nonneg u hr'.ne')]
  exact Int.emod_lt_of_pos u hr'

theorem ray_shift_le {n d r : ℕ} {u z c H : ℤ} (hn : n ≤ d)
    (hu : |u - c| ≤ H) (hz : |u - z| ≤ (r : ℤ)) :
    |z + ((n * r : ℕ) : ℤ) * (u - z) - c| ≤ H + ((d : ℤ) * r + 1) * r := by
  have hnd : ((n * r : ℕ) : ℤ) ≤ (d : ℤ) * r := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (Int.natCast_nonneg r)
  have hscale : |((n * r : ℕ) : ℤ) - 1| ≤ (d : ℤ) * r + 1 := by
    rw [abs_le]
    constructor <;> linarith only [hnd, Int.natCast_nonneg (n * r)]
  calc
    _ = |(u - c) + (((n * r : ℕ) : ℤ) - 1) * (u - z)| := by congr 1; ring
    _ ≤ |u - c| + |(((n * r : ℕ) : ℤ) - 1) * (u - z)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add hu (mul_le_mul hscale hz (abs_nonneg _) (by positivity))

/-- All d+1 samples are in the principal lattice and in one enlarged
box, independently of the chosen point in the original box. -/
theorem lattice_rays [Fintype ι] {r d : ℕ} {a : R} (hr : 0 < r) (ha : a ∣ (r : R))
    (b : Module.Basis ι ℤ R) {c x : R} {H : ℤ} (hx : coordBox b c H x) :
    ∃ z : R, ∀ n : ℕ, n ≤ d →
      a ∣ z + (n * r) • (x - z) ∧
      coordBox b c (H + ((d : ℤ) * r + 1) * r) (z + (n * r) • (x - z)) := by
  obtain ⟨z,hz,hclose⟩ := rounded_multiple hr b x
  refine ⟨z,?_⟩
  intro n hn
  constructor
  · rw [nsmul_eq_mul, Nat.cast_mul]
    exact dvd_add (ha.trans hz) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
  · intro i
    change |b.equivFun (z + (n * r) • (x - z)) i - b.equivFun c i| ≤ _
    rw [map_add, Pi.add_apply, map_nsmul, Pi.smul_apply, nsmul_eq_mul, map_sub, Pi.sub_apply]
    exact ray_shift_le (r := r) hn (hx i) (hclose i).le

end SarnakK.Forms
