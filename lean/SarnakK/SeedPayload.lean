module

public import SarnakK.SeedInput
public import SarnakK.IdealPair

/-!
# Finite seed message and its cardinality

A single quotient element stores all divisibility tests. Each divisor
adds n binary tests of the inverse time and n residue vectors. In
particular the number of original sites never multiplies this cost.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory Seed Finset
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
    {q : Ideal (𝓞 K)} {P : Finset (𝓞 K)} {d : 𝓞 K} {n : ℕ}
local notation "Y" => TimedOrbit K

abbrev SeedPayload (q : Ideal (𝓞 K)) (hp : ∀ d : ↥P, d.val ≠ 0) (n : ℕ) :=
  (𝓞 K ⧸ q) × (∀ d : ↥P, SeedEntry (hp d) n)

def seedPayload (e : Coordinates K) (hq : q ≠ ⊥) (hp : ∀ d : ↥P, d.val ≠ 0) (n : ℕ)
    (y : Y) : SeedPayload q hp n :=
  (readIdeal e q hq y.2,fun d => seedEntry e (hp d) n y)

theorem seedPayload_measurable [MeasurableSpace (𝓞 K ⧸ q)]
    (e : Coordinates K) (hq : q ≠ ⊥) (hp : ∀ d : ↥P, d.val ≠ 0) (n : ℕ) :
    Measurable (seedPayload e hq hp n) := by
  let m := idealModulus q hq
  let r (z : SeedLayer K m) := Ideal.Quotient.mk q (residueLift e m z)
  have hq' : Measurable (fun y : Y => readIdeal e q hq y.2) :=
    (measurable_of_finite r).comp
      ((measurable_pi_apply m).comp (measurable_snd.comp measurable_snd))
  exact hq'.prodMk (measurable_pi_iff.mpr fun d => seedEntry_measurable e (hp d) n)

theorem seedEntry_card (hd : d ≠ 0) (n : ℕ) :
    Fintype.card (SeedEntry hd n) =
      2^n * ∏ i : Fin n,
        (Ideal.absNorm (Ideal.span {d}) * (i.val + 1)) ^ Module.finrank ℚ K := by
  simp only [SeedEntry,BaseCode,SeedLayer,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_pi,ZMod.card]
  rfl

theorem seedEntry_bound (hd : d ≠ 0) (n : ℕ) {B : ℕ}
    (hB : Ideal.absNorm (Ideal.span {d}) ≤ B) :
    Fintype.card (SeedEntry hd n) ≤
      2^n * ((B * (n+1)) ^ Module.finrank ℚ K) ^ n := by
  rw [seedEntry_card]
  apply Nat.mul_le_mul_left
  have h (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      (Ideal.absNorm (Ideal.span {d}) * (i.val + 1)) ^ Module.finrank ℚ K ≤
        (B * (n+1)) ^ Module.finrank ℚ K :=
    Nat.pow_le_pow_left (Nat.mul_le_mul hB (Nat.succ_le_succ i.isLt.le)) _
  simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod h

theorem seedPayload_bound [Fintype (𝓞 K ⧸ q)]
    (hp : ∀ d : ↥P, d.val ≠ 0) (n : ℕ) {B : ℕ}
    (hB : ∀ d ∈ P, Ideal.absNorm (Ideal.span {d}) ≤ B) :
    Fintype.card (SeedPayload q hp n) ≤
      Ideal.absNorm q * (2^n * ((B * (n+1)) ^ Module.finrank ℚ K) ^ n) ^ P.card := by
  rw [Fintype.card_prod,Fintype.card_pi,ideal_quotient_card]
  apply Nat.mul_le_mul_left
  simpa only [prod_const,card_univ,Fintype.card_coe] using
    prod_le_prod (s := univ) (fun d _ => seedEntry_bound (hp d) n (hB d.val d.property))

end SarnakK.OrdinaryLaw
