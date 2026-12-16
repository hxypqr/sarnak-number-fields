module

public import SarnakK.IdealMoment
public import SarnakK.SignBridgeAligned

/-!
# Normalizing a fixed alignment class

The public ideal can be finer than the alignment modulus.
The normalized indicator has expectation one independently of the
index, so its size does not enter the concentration estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
variable {q : Ideal (𝓞 K)} {H : ℕ}
    (h : q ≤ Ideal.span ({(H : 𝓞 K)} : Set (𝓞 K))) (z : ModRing K H)

def alignmentDensity (b : 𝓞 K ⧸ q) : ℝ :=
  if Ideal.Quotient.factor h b = z then (H : ℝ)^dK else 0

theorem alignmentDensity_nonneg (b : 𝓞 K ⧸ q) : 0 ≤ alignmentDensity h z b := by
  unfold alignmentDensity
  split <;> positivity

theorem alignmentDensity_mean [Fintype (𝓞 K ⧸ q)] :
    (𝔼 b, alignmentDensity h z b) = 1 := by
  have hsurj := Ideal.Quotient.factor_surjective h
  let _ : Finite (ModRing K H) := Finite.of_surjective _ hsurj
  let _ := Fintype.ofFinite (ModRing K H)
  refine (uniform_factor_mean (Ideal.Quotient.factor h) hsurj
    (fun a => if a = z then (H : ℝ)^dK else 0)).trans ?_
  have hc : (0 : ℝ) < (Fintype.card (ModRing K H) : ℝ) := by positivity
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq' z (fun _ => (H : ℝ)^dK)]
  rw [card_modRing,Nat.cast_pow] at hc ⊢
  exact div_self hc.ne'

theorem alignmentDensity_mem (n : 𝓞 K) (hn : 0 < alignmentDensity h z (Ideal.Quotient.mk q n)) :
    reduceMod K H n = z := by
  unfold alignmentDensity at hn
  rw [Ideal.Quotient.factor_mk] at hn
  split at hn
  · assumption
  · exact (lt_irrefl _ hn).elim

theorem alignmentDensity_sum (A : Finset (𝓞 K)) (f : 𝓞 K → ℝ) :
    (∑ n ∈ A, alignmentDensity h z (Ideal.Quotient.mk q n) * f n) =
      (H : ℝ)^dK * ∑ n ∈ alignedClass H A z, f n := by
  rw [alignedClass,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hg : alignmentDensity h z (Ideal.Quotient.mk q n) =
      if reduceMod K H n = z then (H : ℝ)^dK else 0 := by
    unfold alignmentDensity
    rw [Ideal.Quotient.factor_mk]
  rw [hg]
  by_cases hn : reduceMod K H n = z <;> simp only [hn,ite_true,ite_false,zero_mul,mul_zero]

theorem eventually_all_choices {J : ℕ → Type} [∀ n, Nonempty (J n)] {p : ∀ n, J n → Prop}
    (h : ∀ f : ∀ n, J n, ∀ᶠ n in atTop, p n (f n)) :
    ∀ᶠ n in atTop, ∀ i, p n i := by
  have hs (n : ℕ) : ∃ i, p n i → ∀ j, p n j := by
    by_cases hp : ∀ j, p n j
    · exact ⟨Classical.arbitrary _,fun _ => hp⟩
    · obtain ⟨j,hj⟩ := not_forall.mp hp
      exact ⟨j,fun hi => (hj hi).elim⟩
  choose f hf using hs
  exact (h f).mono hf

end SarnakK.OrdinaryLaw
