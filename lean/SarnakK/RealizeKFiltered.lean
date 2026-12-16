module

public import SarnakK.RealizeKShift

/-!
# Reduction from a filtered interval inverse theorem on [1,N]

The test can have supremum norm as large as the complexity. The
correlation has no conjugation and the orbit is specified by its
group differences. Division by the complexity costs one exponent
increment in the elementary envelope.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Malcev PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

namespace CoordinateInverse
variable {r s D B C z : ℕ}

theorem square_budget (C z : ℕ) : budget C z ^ 2 ≤ budget (C+1) z := by
  unfold budget
  rw [← pow_mul,pow_succ (z+2) C]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

namespace Table

variable (T : Table r s D)

def enlarge (h : D ≤ B) : Table r s B where
  G := T.G
  group := inferInstance
  law := T.law
  zero := T.zero
  sorted := T.sorted
  closed := T.closed
  positive := T.positive
  bound := T.bound
  product i a := ⟨(T.product i a).1.trans h,(T.product i a).2.trans h⟩
  inverse i a := ⟨(T.inverse i a).1.trans h,(T.inverse i a).2.trans h⟩

structure BoundedTest (F : T.G → ℂ) : Prop where
  bound : ∀ x, ‖F x‖ ≤ D
  periodic : ∀ x a, ChainLaw.IntegralAt T.law.coord a → F (x*a) = F x
  lip : ∀ x y, ‖F x - F y‖ ≤ D * ‖T.law.coord (x*y⁻¹)‖

theorem normalize {F : T.G → ℂ} (h : T.BoundedTest F) (hd : 0 < D) (hb : D ≤ B) :
    (T.enlarge hb).Test (fun x => conj (F x / D)) := by
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun x => ?_,fun x a ha => congrArg (fun w : ℂ => conj (w / D)) (h.periodic x a ha),fun x y => ?_⟩
  · rw [Complex.norm_conj,norm_div,Complex.norm_natCast]
    exact (div_le_one hd').mpr (h.bound x)
  rw [← map_sub,Complex.norm_conj,← sub_div,norm_div,Complex.norm_natCast]
  have hx := div_le_self (norm_nonneg (F x - F y)) (Nat.one_le_cast.mpr hd)
  exact (hx.trans (h.lip x y)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (norm_nonneg _))

theorem normalized_word {F : T.G → ℂ} (h : T.BoundedTest F) (hd : 0 < D) (hb : D ≤ B)
    {g : ℤ → T.G} (hg : T.Adapted g) :
    Covers (T.enlarge hb) (fun n => conj (F (g (n+1)) / D)) :=
  ⟨_,T.normalize h hd hb,fun n => g (n+1),(hg.shift 1).trajectory,fun _ => rfl⟩

end Table

theorem normalized_correlation {N : ℕ} {f : ℤ → ℝ} {w : ℤ → ℂ}
    (hd : 0 < D) (hb : D^2 ≤ B)
    (hc : (D:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f (n-1):ℂ) * w n‖) :
    (B:ℝ)⁻¹ ≤ ‖𝔼 n ∈ intSegment N, (f n:ℂ) * conj (conj (w (n+1) / D))‖ := by
  simp only [starRingEnd_self_apply,← mul_div_assoc,← Finset.expect_div,norm_div,
    Complex.norm_natCast,mean_shift]
  refine le_trans ?_ (div_le_div_of_nonneg_right hc (Nat.cast_nonneg D))
  rw [← one_div,← one_div,div_div,← sq]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb)

def FilteredAt (k s C : ℕ) : Prop :=
  ∀ z : ℕ, 0 < z → s ≤ budget C z ∧
    ∀ N : ℕ, budget C z ≤ N → ∀ f : ℤ → ℝ, (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
      (z:ℝ)⁻¹ / 2 ≤ boxUniformity (positiveInterval N) k f →
      ∃ r ≤ budget C z, ∃ T : Table r s (budget C z),
        ∃ F : T.G → ℂ, T.BoundedTest F ∧ ∃ g : ℤ → T.G, T.Adapted g ∧
          (budget C z : ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * F (g n)‖

theorem FilteredAt.pointwise {k : ℕ} (h : FilteredAt k s C) : Pointwise k s (C+1) := by
  intro z hz
  obtain ⟨hs,hz'⟩ := h z hz
  have hd : 0 < budget C z := lt_of_lt_of_le (by decide : 0 < 2) (budget_two C z)
  have hb := (Nat.le_self_pow (by decide : 2 ≠ 0) (budget C z)).trans (square_budget C z)
  refine ⟨hs.trans hb,?_⟩
  intro N hN f hf hu
  rw [uniformity_shift] at hu
  obtain ⟨r,hr,T,F,hF,g,hg,hc⟩ :=
    hz' N (hb.trans hN) _ (fun _ _ => hf _) hu
  exact ⟨r,hr.trans hb,T.enlarge hb,_,T.normalized_word hF hd hb hg,
    normalized_correlation (w := F ∘ g) hd (square_budget C z) hc⟩

end CoordinateInverse

def FilteredInverse : Prop :=
  ∀ n : ℕ, ∃ k ≥ n, ∃ s C : ℕ, CoordinateInverse.FilteredAt k s C

theorem FilteredInverse.coordinate (h : FilteredInverse) : CoordinateInverse := by
  intro n
  obtain ⟨k,hk,s,C,h⟩ := h n
  exact ⟨k,hk,s,C+1,h.pointwise⟩

end SarnakK.Hecke
