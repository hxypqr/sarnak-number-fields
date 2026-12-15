module

public import SarnakK.IdealPair

/-!
# Exact moments of divisibility marks

The ambient quotient is arbitrary as long as it resolves both ideals.
In particular the product moment applies to overlapping squarefree
rows, powers of the same prime ideal, and nonprincipal ideals.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical BigOperators

theorem uniform_factor_mean {R S : Type} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] (φ : R →+* S) (hs : Function.Surjective φ) (f : S → ℝ) :
    (𝔼 x, f (φ x)) = 𝔼 y, f y := by
  have h₁ (y : S) : (𝔼 x, f (φ x + y)) = 𝔼 x, f (φ x) := by
    obtain ⟨a, rfl⟩ := hs y
    refine Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => ?_)
    change f (φ x + φ a) = f (φ (x + a))
    rw [map_add]
  have h₂ (x : R) : (𝔼 y, f (φ x + y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addLeft (φ x)) _ _ (fun _ => rfl)
  have h := Finset.expect_comm Finset.univ Finset.univ (fun (y : S) (x : R) => f (φ x + y))
  simpa only [h₁, h₂, Fintype.expect_const] using h

variable {K : Type} [Field K] [NumberField K] {T p q : Ideal (𝓞 K)}

def idealMark (hp : T ≤ p) (z : 𝓞 K ⧸ T) : ℝ :=
  if Ideal.Quotient.factor hp z = 0 then (Ideal.absNorm p : ℝ) else 0

theorem idealMark_mk (hp : T ≤ p) (x : 𝓞 K) :
    idealMark hp (Ideal.Quotient.mk T x) = if x ∈ p then (Ideal.absNorm p : ℝ) else 0 := by
  simp only [idealMark, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem idealMark_mean [Fintype (𝓞 K ⧸ T)] (hp : T ≤ p) :
    (𝔼 z, idealMark hp z) = 1 := by
  have hs := Ideal.Quotient.factor_surjective hp
  have : Finite (𝓞 K ⧸ p) := Finite.of_surjective _ hs
  let _ := Fintype.ofFinite (𝓞 K ⧸ p)
  refine (uniform_factor_mean (Ideal.Quotient.factor hp) hs
    (fun y => if y = 0 then (Ideal.absNorm p : ℝ) else 0)).trans ?_
  rw [Fintype.expect_eq_sum_div_card, ← ideal_quotient_card p]
  have h : (Fintype.card (𝓞 K ⧸ p) : ℝ) ≠ 0 := by positivity
  simp [h]

theorem idealMark_product (hp : T ≤ p) (hq : T ≤ q) (z : 𝓞 K ⧸ T) :
    idealMark hp z * idealMark hq z =
      (Ideal.absNorm (p ⊔ q) : ℝ) * idealMark (le_inf hp hq) z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hnorm : Ideal.absNorm (p ⊔ q) * Ideal.absNorm (p ⊓ q) =
      Ideal.absNorm p * Ideal.absNorm q := by
    rw [← map_mul, Ideal.sup_mul_inf, map_mul]
  have hmem : x ∈ p ⊓ q ↔ x ∈ p ∧ x ∈ q := Iff.rfl
  simp only [idealMark_mk, hmem]
  by_cases hx : x ∈ p
  · by_cases hy : x ∈ q
    · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (And.intro hx hy)]
      exact_mod_cast hnorm.symm
    · simp [hy]
  · simp [hx]

/-- The finite Haar integral of K_p K_q is N(p+q). -/
theorem idealMark_moment [Fintype (𝓞 K ⧸ T)] (hp : T ≤ p) (hq : T ≤ q) :
    (𝔼 z, idealMark hp z * idealMark hq z) = (Ideal.absNorm (p ⊔ q) : ℝ) := by
  simp only [idealMark_product hp hq, ← Finset.mul_expect, idealMark_mean, mul_one]

private theorem idealMark_period (hp : T ≤ p) (z : 𝓞 K ⧸ T) {x : 𝓞 K} (hx : x ∈ p) :
    idealMark hp (z + Ideal.Quotient.mk T x) = idealMark hp z := by
  simp only [idealMark, map_add, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, add_zero]

/-- For a nonzero shift there is an additional compatibility condition
at every prime power common to the two moduli. -/
theorem idealMark_shifted_moment [Fintype (𝓞 K ⧸ T)]
    (hp : T ≤ p) (hq : T ≤ q) (d : 𝓞 K) :
    (𝔼 z, idealMark hp z * idealMark hq (z + Ideal.Quotient.mk T d)) =
      if d ∈ p ⊔ q then (Ideal.absNorm (p ⊔ q) : ℝ) else 0 := by
  split
  · rename_i hd
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hd
    refine Eq.trans ?_ (idealMark_moment hp hq)
    refine Fintype.expect_equiv (Equiv.addRight (Ideal.Quotient.mk T x)) _ _ (fun z => ?_)
    change _ = idealMark hp (z + Ideal.Quotient.mk T x) * idealMark hq (z + Ideal.Quotient.mk T x)
    rw [map_add, ← add_assoc, idealMark_period hq _ hy, idealMark_period hp _ hx]
  · rename_i hd
    refine Finset.expect_eq_zero fun z _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_add, idealMark_mk, idealMark_mk]
    by_cases hx : x ∈ p
    · have hy : x + d ∉ q := fun h =>
        hd (Submodule.mem_sup.mpr ⟨-x, p.neg_mem hx, x + d, h, by abel⟩)
      rw [ite_eq_right hy, mul_zero]
    · rw [ite_eq_right hx, zero_mul]

end SarnakK
