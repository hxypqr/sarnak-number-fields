module

public import SarnakK.IdealMoment
public import SarnakK.UniformResidue

/-!
# Two simultaneous congruences in ordinary number-field windows

The moduli are arbitrary fixed nonzero ideals. We keep the actual
window cardinality in the main term so that no positive lower density
assumption is needed. The shift is an element of the ring of integers.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
  {A : ℝ → Finset (𝓞 K)} {W : ℝ → ℝ}
  {p q : Ideal (𝓞 K)}

def latticeMark (p : Ideal (𝓞 K)) (n : 𝓞 K) : ℝ :=
  if n ∈ p then (Ideal.absNorm p : ℝ) else 0

theorem latticeMark_correlation (reg : RegularWindows A W)
    (hp : p ≠ ⊥) (hq : q ≠ ⊥) (d : 𝓞 K) :
    Tendsto (fun R => (∑ n ∈ A R,
      (latticeMark p n * latticeMark q (n + d) -
        if d ∈ p ⊔ q then (Ideal.absNorm (p ⊔ q) : ℝ) else 0)) / W R) atTop (𝓝 0) := by
  have : Finite (𝓞 K ⧸ (p * q)) := by
    apply (Ideal.absNorm_ne_zero_iff _).mp
    rw [map_mul]
    exact mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp)
      (Ideal.absNorm_eq_zero_iff.not.mpr hq)
  let _ := Fintype.ofFinite (𝓞 K ⧸ (p * q))
  have h₁ : p * q ≤ p := Ideal.mul_le_left
  have h₂ : p * q ≤ q := Ideal.mul_le_right
  have h := uniform_residue reg (p * q)
    (fun z => idealMark h₁ z * idealMark h₂ (z + Ideal.Quotient.mk (p * q) d))
  simp only [idealMark_shifted_moment h₁ h₂ d, ← map_add, idealMark_mk] at h
  exact h

/-- Count the lattice points with n ∈ p and n + d ∈ q. If the two
conditions are compatible, the density is the reciprocal index of
the intersection. Otherwise the predicted density is zero. -/
theorem two_ideal_density (reg : RegularWindows A W)
    (hp : p ≠ ⊥) (hq : q ≠ ⊥) (d : 𝓞 K) :
    Tendsto (fun R =>
      ((((A R).filter (fun n => n ∈ p ∧ n + d ∈ q)).card : ℝ) -
        ((A R).card : ℝ) *
          (if d ∈ p ⊔ q then 1 / (Ideal.absNorm (p ⊓ q) : ℝ) else 0)) / W R)
      atTop (𝓝 0) := by
  let c := (Ideal.absNorm p : ℝ) * (Ideal.absNorm q : ℝ)
  have hc : c ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hp))
    (Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hq))
  have he : (Ideal.absNorm (p ⊔ q) : ℝ) * (Ideal.absNorm (p ⊓ q) : ℝ) = c := by
    unfold c
    rw [← Nat.cast_mul, ← map_mul, Ideal.sup_mul_inf, map_mul, Nat.cast_mul]
  have hi : (Ideal.absNorm (p ⊓ q) : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hc he.symm
  have hm : (if d ∈ p ⊔ q then (Ideal.absNorm (p ⊔ q) : ℝ) else 0) / c =
      if d ∈ p ⊔ q then 1 / (Ideal.absNorm (p ⊓ q) : ℝ) else 0 := by
    by_cases h : d ∈ p ⊔ q
    · rw [ite_eq_left h, ite_eq_left h, div_eq_div_iff hc hi, one_mul, he]
    · simp [h]
  have hz (n : 𝓞 K) : latticeMark p n * latticeMark q (n + d) / c =
      if n ∈ p ∧ n + d ∈ q then (1 : ℝ) else 0 := by
    by_cases h : n ∈ p
    · by_cases h' : n + d ∈ q
      · rw [ite_eq_left (And.intro h h'), latticeMark, latticeMark, ite_eq_left h, ite_eq_left h']
        exact div_self hc
      · simp [latticeMark, h']
    · simp [latticeMark, h]
  have ht := (latticeMark_correlation reg hp hq d).div_const c
  rw [zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  rw [div_right_comm, Finset.sum_div]
  simp only [sub_div, hz, hm, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.sum_boole]

end SarnakK
