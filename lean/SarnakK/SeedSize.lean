module

public import SarnakK.SeedPlan

/-!
# Explicit sampling size and aggregate row weight

The additive one in the coset packing estimate is paid for with the
maximal norm. The weak divisors introduce just the norm of the fixed
denominator. These estimates hold simultaneously at all residues.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open NumberField Finset Seed
open scoped Classical BigOperators

variable {K I E : Type} [Field K] [NumberField K] [Fintype I] [Fintype E]
    {q : Ideal (𝓞 K)} {J : Finset K} {a : I → 𝓞 K} {v : E → 𝓞 K}
    (D : InitialBox J q a v)

omit [Fintype I] [Fintype E] in
theorem InitialBox.card_bound (hμ : ∑ d ∈ D.P, invNorm d = D.μ)
    {B : ℝ} (hB : ∀ d ∈ D.P, (Ideal.absNorm (Ideal.span {d}) : ℝ) ≤ B) :
    (D.P.card : ℝ) ≤ B * D.μ := by
  rw [← hμ,mul_sum]
  have hu (d : 𝓞 K) (hd : d ∈ D.P) : 1 ≤ B * invNorm d := by
    have hp : 0 < (Ideal.absNorm (Ideal.span {d}) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h =>
        D.nz d hd (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))))
    rw [invNorm,← div_eq_mul_inv,one_le_div hp]
    exact hB d hd
  simpa using sum_le_sum hu

omit [Fintype I] [Fintype E] in
theorem InitialBox.weak_mass (hμ : ∑ d ∈ D.P, invNorm d = D.μ)
    {u : 𝓞 K} (hu : u ≠ 0) (hm : ∀ d ∈ D.P, D.b d * u = d) :
    (∑ d ∈ D.P, invNorm (D.b d)) = (Ideal.absNorm (Ideal.span {u}) : ℝ) * D.μ := by
  have hn : (Ideal.absNorm (Ideal.span {u}) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (fun h => hu (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h)))
  rw [← hμ,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have he : Ideal.span ({d} : Set (𝓞 K)) = Ideal.span {D.b d} * Ideal.span {u} := by
    rw [Ideal.span_singleton_mul_span_singleton,hm d hd]
  rw [invNorm,invNorm,he,map_mul,Nat.cast_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem InitialBox.weight_cap (ha : Function.Injective a) (hμ : ∑ d ∈ D.P, invNorm d = D.μ)
    (hr : ∀ d ∈ D.P, q ≤ Ideal.span {d})
    {B L : ℝ} (hB : ∀ d ∈ D.P, (Ideal.absNorm (Ideal.span {d}) : ℝ) ≤ B)
    (hpack : ∀ M : Ideal (𝓞 K), M ≠ ⊥ → ∀ w : 𝓞 K ⧸ M,
      ((univ.filter fun i => w = Ideal.Quotient.mk M (a i)).card : ℝ) ≤
        1 + L / (Ideal.absNorm M : ℝ)) (z : 𝓞 K ⧸ q) :
    (∑ i ∈ (D.plan z).record.active, (D.plan z).record.ρ i) ≤
      (B + L) / Fintype.card I := by
  have h := (total_hit_bound (P := D.P) (b := id) z a hr D.nz hpack).trans
    (add_le_add (D.card_bound hμ hB) (le_of_eq (congrArg (L * ·) hμ)))
  refine (D.sum ha z).trans ((mul_le_mul_of_nonneg_left h (div_nonneg
    (inv_nonneg.mpr D.mass_pos.le) (Nat.cast_nonneg _))).trans_eq ?_)
  rw [div_mul_eq_mul_div,← add_mul,mul_comm (B+L),← mul_assoc,inv_mul_cancel₀ D.mass_pos.ne',one_mul]

theorem InitialBox.sample_size (hμ : ∑ d ∈ D.P, invNorm d = D.μ)
    {u : 𝓞 K} (hu : u ≠ 0) (hm : ∀ d ∈ D.P, D.b d * u = d)
    (hr : ∀ d ∈ D.P, q ≤ Ideal.span {D.b d})
    {B L : ℝ} (hB : ∀ d ∈ D.P, (Ideal.absNorm (Ideal.span {d}) : ℝ) ≤ B)
    (hpack : ∀ M : Ideal (𝓞 K), M ≠ ⊥ → ∀ w : 𝓞 K ⧸ M,
      ((univ.filter fun i => w = Ideal.Quotient.mk M (v i)).card : ℝ) ≤
        1 + L / (Ideal.absNorm M : ℝ)) (z : 𝓞 K ⧸ q) :
    ((D.plan z).record.eligible.card : ℝ) ≤
      (B + L * (Ideal.absNorm (Ideal.span {u}) : ℝ)) * D.μ / D.low := by
  have hn (d) (hd : d ∈ D.P) : D.b d ≠ 0 := by
    intro h
    exact D.nz d hd (by rw [← hm d hd,h,zero_mul])
  rw [le_div_iff₀ D.low_pos]
  refine (D.eligible z).trans ((total_hit_bound z v hr hn hpack).trans ?_)
  rw [D.weak_mass hμ hu hm,add_mul,mul_assoc]
  exact add_le_add (D.card_bound hμ hB) le_rfl

end SarnakK.Sampling
