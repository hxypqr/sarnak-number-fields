module

public import SarnakK.SignBridgeShiftPower
public import SarnakK.SignBridgeNetCount
public import SarnakK.SignBridgeProbes

/-!
# A common box for the quotients by ordinary integers
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]

variable {e : Coordinates K} {j N m : ℕ}

omit [NumberField K] in
theorem active_origin {B : Finset (𝓞 K)} {p : 𝓞 K} {r : LatticeClass p} {x : 𝓞 K}
    (hx : x ∈ sliceSupport B p r) : sliceOrigin B p r ∈ B := by
  obtain ⟨y,hy,_⟩ := Finset.mem_image.mp hx
  obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
  have he : ∃ x : ↥B, latticeClass p x.val = r := ⟨⟨y,hy⟩,hr⟩
  rw [sliceOrigin,ite_eq_left he]
  obtain ⟨w,hw,_⟩ := rowOrigin_exists (fun x : ↥B => x.val) p r
    (v := ⟨y,hy⟩) hr
  rw [hw]
  exact w.property

theorem quotient_box (hj : 0 < j) (hN : N ≤ j*m)
    (r : LatticeClass (j : 𝓞 K)) (x : 𝓞 K)
    (hx : x ∈ sliceSupport (cube e N) (j:𝓞 K) r) : offset e m + x ∈ cube e (2*m) := by
  have h₀ := active_origin hx
  have h₁ := (mem_sliceSupport _ _ _ (Nat.cast_ne_zero.mpr hj.ne') _).mp hx
  rw [mem_cube_coords]
  intro i
  have ha := (mem_cube_coords e _ _).mp h₀ i
  have hb := (mem_cube_coords e _ _).mp h₁ i
  rw [slicePoint,← nsmul_eq_mul,map_add,map_nsmul,Pi.add_apply,Pi.smul_apply,
    nsmul_eq_mul] at hb
  have hm : (N:ℤ) ≤ j*(m:ℤ) := by exact_mod_cast hN
  have hu : e x i < m := lt_of_mul_lt_mul_left (a := (j:ℤ)) (by omega) (by positivity)
  have hl : -(m:ℤ) < e x i := by
    refine lt_of_mul_lt_mul_left (a := (j:ℤ)) ?_ (by positivity)
    rw [mul_neg]
    omega
  rw [map_add,Pi.add_apply,offset_apply]
  omega

def quotientWord (e : Coordinates K) (N j m : ℕ) (f : 𝓞 K → ℂ)
    (r : LatticeClass (j:𝓞 K)) (y : 𝓞 K) : ℂ :=
  f (slicePoint (cube e N) (j:𝓞 K) r (y - offset e m))

theorem quotient_zero (hj : 0 < j) (hN : N ≤ j*m) {f : 𝓞 K → ℂ}
    (hf : ∀ x, x ∉ cube e N → f x = 0) (r : LatticeClass (j:𝓞 K))
    (y : 𝓞 K) (hy : y ∉ cube e (2*m)) : quotientWord e N j m f r y = 0 := by
  refine hf _ fun hx => hy ?_
  simpa only [add_sub_cancel] using quotient_box hj hN r (y-offset e m)
    ((mem_sliceSupport _ _ _ (Nat.cast_ne_zero.mpr hj.ne') _).mpr hx)

set_option maxHeartbeats 600000 in
theorem quotient_power (hj : 0 < j) (hm : 0 < m) (hN : N ≤ j*m) {f : 𝓞 K → ℂ}
    (hf : ∀ x, x ∉ cube e N → f x = 0) (r : LatticeClass (j:𝓞 K)) (n : ℕ) :
    complexBoxUniformity (cube e (2*m)) (n+1) (quotientWord e N j m f r) ^ (2^(n+1) : ℕ) ≤
      complexBoxUniformity (sliceSupport (cube e N) (j:𝓞 K) r) (n+1)
        (fun x => f (slicePoint (cube e N) (j:𝓞 K) r x)) ^ (2^(n+1) : ℕ) := by
  have := modRing_finite K (show 0 < 2*(2*m) by positivity)
  let _ := Fintype.ofFinite (ModRing K (2*(2*m)))
  let g (x : 𝓞 K) := f (slicePoint (cube e N) (j:𝓞 K) r x)
  have hg (x : 𝓞 K) (hx : x ∉ sliceSupport (cube e N) (j:𝓞 K) r) : g x = 0 := by
    exact hf _ (mt (mem_sliceSupport (cube e N) (j:𝓞 K) r (Nat.cast_ne_zero.mpr hj.ne') x).mpr hx)
  exact shifted_power (preservesDiff_cube e (H := 2*m) le_rfl)
    (quotient_box (e := e) hj hN r) n g hg

end SarnakK.PrimeTransfer.MarkWave.Short
