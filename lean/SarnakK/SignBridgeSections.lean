module

public import SarnakK.SignBridgeNetCount
public import SarnakK.MarkWavePrimes

/-!
# Short sections uniform in the prime cell
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke OrdinaryLaw

def principal (p : 𝓞 K) : 𝓞 K →+ LatticeClass p := (latticeClass p).toAddMonoidHom

omit [NumberField K] in
theorem principal_kernel (p : 𝓞 K) :
    (principal p).ker = (Ideal.span {p}).toAddSubgroup := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

def radius (C : ℝ) (P : ℕ) := ⌊(C*P)^2⌋₊

theorem section_one {e : Coordinates K} {p : 𝓞 K} (hp : p ≠ 0) {C : ℝ} {P : ℕ}
    (hc : 1 ≤ C) (hP : 0 < P) (hb : ‖timeMul e p‖ ≤ C*P) :
    Nonempty (SectionAt e (principal p) (radius C P)) := by
  obtain ⟨S⟩ := short_section e hp rfl
  refine ⟨S.rep,S.residue,fun r => ?_⟩
  refine (mem_centredBox e _ _).mp ?_
  rw [raw_centred _ (sq_nonneg _)]
  obtain ⟨x,hx,hx'⟩ := S.small r
  rw [← hx']
  have hm : 1 ≤ C*P := one_le_mul_of_one_le_of_one_le hc (by exact_mod_cast hP)
  exact ((timeMul e p).le_opNorm _).trans
    (((mul_le_of_le_one_right (norm_nonneg _) hx).trans hb).trans (le_self_pow₀ hm (by decide)))

theorem sections (e : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : BallSupply K) (P : ℕ) (T : Finset (𝓞 K)), T ⊆ A.T P →
      (∀ p : ↥T, Nonempty (SectionAt e (principal p.val) (radius C P))) ∧
      ∀ p u : ↥T, p ≠ u →
        Nonempty (SectionAt e ((principal p.val).prod (principal u.val)) (radius C P)) := by
  obtain ⟨c,hc,ht⟩ := MarkWave.multiplier_bound e
  let C := max 1 c
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro A P T h
  have hb (p : ↥T) : ‖timeMul e p.val‖ ≤ C*P :=
    (ht A P p.val (h p.property)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hp (p : ↥T) : p.val ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (A.bounds P _ (h p.property)).1.ne_zero
  refine ⟨fun p => section_one (hp p) hC ((A.full P _).mp (h p.property)).1 (hb p),?_⟩
  intro p u hpu
  have hpr : ∀ a ∈ T, Prime (Ideal.span {a}) := fun a ha => (A.bounds P a (h ha)).1
  have hin : Set.InjOn (fun a : 𝓞 K => Ideal.span ({a} : Set (𝓞 K))) ↑T :=
    fun _ hx _ hy => A.inj P (h hx) (h hy)
  obtain ⟨w,hw,he⟩ := MarkWave.pair_section (hp p) (hp u)
    (distinct_prime_ideals hpr hin hpu) (hb p) (hb u)
  exact ⟨w,he,fun r => (mem_centredBox _ _ _).mp (hw r)⟩

end SarnakK.DifferenceLaw
