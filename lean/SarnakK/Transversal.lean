module

public import SarnakK.CubeCount
public import SarnakK.LatticeMean
public import SarnakK.AlignedStarts

/-!
# Exact transversals and aligned starts in an integral coordinate cube

The half-open H-cube maps bijectively to the quotient by the rational
integer H, even at ramified primes. This uses injectivity on the cube,
which only needs modulus H, and the exact quotient cardinality H^D.
The negative offsets are the target residues for divisibility of n + v.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- A top prime of norm greater than 2^D is coprime to every dyadic
alignment modulus. This also covers ramification above 2. -/
theorem dyadic_prime_coprime (n : ℕ) {p : Ideal (𝓞 K)} (hp : p.IsPrime)
    (hsize : 2 ^ Module.finrank ℚ K < Ideal.absNorm p) :
    IsCoprime (Ideal.span {((2^n : ℕ) : 𝓞 K)}) p := by
  have hp0 : p ≠ ⊥ := fun h =>
    ((Nat.zero_le _).trans_lt hsize).ne' (Ideal.absNorm_eq_zero_iff.mpr h)
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra h
  have he := (hp.isMaximal_of_ne_bot hp0).eq_of_le h le_sup_right
  have hle : Ideal.span {((2^n : ℕ) : 𝓞 K)} ≤ p := le_sup_left.trans he.ge
  have hpow := (Ideal.span_singleton_le_iff_mem _).mp hle
  rw [Nat.cast_pow] at hpow
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (hp.mem_of_pow_mem n hpow))
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) hd)) hsize

theorem cube_reduction_bijective (e : Coordinates K) {H : ℕ} (hH : 0 < H) :
    Function.Bijective (fun x : ↥(cube e H) => reduceMod K H x.val) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  let _ := Fintype.ofFinite (ModRing K H)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply reduceMod_zero_of_small e (q := H)
    · rw [map_sub, sub_eq_zero]
      exact hxy
    intro j
    have hx := (mem_cube_coords e H x.val).mp x.property j
    have hy := (mem_cube_coords e H y.val).mp y.property j
    simp only [map_sub, Pi.sub_apply]
    omega
  · rw [Fintype.card_coe, card_cube, card_modRing]

def cube_transversal (e : Coordinates K) {H : ℕ} (hH : 0 < H) :
    ↥(cube e H) ≃ ModRing K H :=
  Equiv.ofBijective _ (cube_reduction_bijective e hH)

theorem neg_cube_injective (e : Coordinates K) (H : ℕ) :
    Function.Injective (fun x : ↥(cube e H) => -x.val) :=
  fun _ _ h => Subtype.ext (neg_injective h)

theorem neg_cube_diameter (e : Coordinates K) {H : ℕ} (x y : ↥(cube e H))
    (j : Fin (Module.finrank ℚ K)) : |(e (-x.val - -y.val) j : ℝ)| ≤ (H : ℝ) := by
  have hx := (mem_cube_coords e H x.val).mp x.property j
  have hy := (mem_cube_coords e H y.val).mp y.property j
  have h : |e (-x.val - -y.val) j| ≤ (H : ℤ) := by
    simp only [map_sub, Pi.sub_apply, map_neg, Pi.neg_apply, abs_le]
    omega
  exact_mod_cast h

/-- For any fixed residue class of starts, averaging over the H-cube
recovers the ordinary average, with the exact density correction H^D. -/
theorem cube_aligned_starts (e : Coordinates K) {H : ℕ} (hH : 0 < H)
    {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ} (reg : RegularWindows A W)
    (a : ModRing K H) (F : ℝ → 𝓞 K → ℝ) {B : ℝ}
    (hB : 0 < B) (hF : ∀ T n, |F T n| ≤ B) :
    Tendsto (fun T => (H : ℝ) ^ Module.finrank ℚ K *
      (𝔼 i : ↥(cube e H), ∑ n ∈ A T, if reduceMod K H n = a then F T (n + i.val) else 0) /
        W T - (∑ n ∈ A T, F T n) / W T) atTop (𝓝 0) := by
  have : Finite (ModRing K H) := modRing_finite K hH
  let _ := Fintype.ofFinite (ModRing K H)
  have ht := aligned_starts reg (Ideal.span {(H : 𝓞 K)}) a
    (fun i : ↥(cube e H) => i.val) (cube_transversal e hH) (fun _ => rfl) F hB hF
  have hc : (H : ℝ) ^ Module.finrank ℚ K = (Fintype.card (ModRing K H) : ℝ) := by
    rw [card_modRing, Nat.cast_pow]
  rw [hc]
  exact ht

end SarnakK
