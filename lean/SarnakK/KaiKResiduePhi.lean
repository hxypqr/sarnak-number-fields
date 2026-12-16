module

public import SarnakK.KaiKResidueRates
public import SarnakK.KaiKResidueUnits

/-!
# Normalization in terms of the units of the quotient ring
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
variable {e : Coordinates K} {N l q M k Q : ℕ} {z t : 𝓞 K}

def phi (K : Type) [Field K] [NumberField K] (q : ℕ) : ℕ := Nat.card (ModRing K q)ˣ

theorem phi_pos (K : Type) [Field K] [NumberField K] (hq : 0 < q) :
    0 < phi K q := by
  let _ : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hq)
  exact Nat.card_pos

theorem unit_product (K : Type) [Field K] [NumberField K] (hq : 0 < q) :
    (∏ p ∈ q.primeFactors, (1-prob K p)) =
      (phi K q:ℝ)/(q:ℝ)^(Module.finrank ℚ K) := by
  let S := q.primeFactors
  have hp (i : ↥S) : i.val.Prime := (Nat.mem_primeFactors.mp i.property).1
  have hd (i : ↥S) : Ideal.span {(q:𝓞 K)} ≤ Ideal.span {(i.val:𝓞 K)} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
      (Nat.cast_dvd_cast (Nat.mem_primeFactors.mp i.property).2.1))
  let π : ModRing K q →+ (∀ i : ↥S, ModRing K i.val) :=
    (RingHom.pi (fun i : ↥S => Ideal.Quotient.factor (hd i))).toAddMonoidHom
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨a,ha⟩ := coordinate_lift K hp Subtype.val_injective y
    exact ⟨reduceMod K q a,funext ha⟩
  let _ : Fintype (ModRing K q) := @Fintype.ofFinite _ (modRing_finite K hq)
  let _ : ∀ i : ↥S, Fintype (ModRing K i.val) :=
    fun i => @Fintype.ofFinite _ (modRing_finite K (hp i).pos)
  let f (i : ↥S) (x : ModRing K i.val) := (1:ℝ) - bad x
  have he (x : ModRing K q) : (∏ i, f i (π x i)) = if IsUnit x then 1 else 0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Eq.trans ?_ ((unit_avoid hq a).trans (by
      by_cases h : IsUnit (reduceMod K q a) <;> simp [reduceMod] at h ⊢))
    refine Eq.trans ?_ (Finset.prod_attach S (fun p => 1-localBad p a))
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [localBad,dite_eq_left (hp i)]
    rfl
  have hf (i : ↥S) : (𝔼 x, f i x) = 1-prob K i.val := by
    unfold f
    rw [Finset.expect_sub_distrib,Fintype.expect_const,prob,dite_eq_left (hp i)]
    rfl
  calc
    _ = ∏ i : ↥S, 𝔼 x, f i x := by
      simp only [hf]
      exact (Finset.prod_attach S (fun p => 1-prob K p)).symm
    _ = 𝔼 x : ModRing K q, ∏ i, f i (π x i) := by
      rw [←expect_prod_coords f,←expect_push π hπ]
    _ = _ := by
      simp only [he,unit_density,card_modRing,phi,Nat.card_eq_fintype_card,Nat.cast_pow]

def main (q l : ℕ) (a : R) : ℝ :=
  if IsUnit (reduceMod K q a) then
    (l:ℝ)^dK / ((phi K q:ℝ) * dedekindZeta_residue K)
  else 0

theorem row_main (hq : 0 < q) (l : ℕ) (a : R) :
    rowMean K l q * mainFactor q a = main q l a := by
  have he : (∏ p ∈ q.primeFactors, primeModelFactor K 1 p) *
      ((phi K q:ℝ)/(q:ℝ)^dK) = 1 := by
    rw [← unit_product K hq,←Finset.prod_mul_distrib]
    simp [factor_cancel]
  have hu : (0:ℝ) < phi K q := Nat.cast_pos.mpr (phi_pos K hq)
  have h₁ : (∏ p ∈ q.primeFactors, primeModelFactor K 1 p) = (q:ℝ)^dK / phi K q := by
    rw [←mul_div_assoc,div_eq_iff (show (q:ℝ)^dK ≠ 0 by positivity),one_mul] at he
    exact (eq_div_iff hu.ne').mpr he
  have hf : (∏ p ∈ q.primeFactors, primeModelFactor K a p) =
      (∏ p ∈ q.primeFactors, primeModelFactor K 1 p) *
      (∏ p ∈ q.primeFactors, (1-localBad p a)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => factor_indicator p a
  rw [mainFactor,hf,h₁,unit_avoid hq,rowMean,main]
  split
  · have hz := dedekindZeta_residue_ne_zero K
    field_simp
  simp

#print axioms row_main

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
