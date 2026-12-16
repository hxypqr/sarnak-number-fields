module

public import SarnakK.KaiKResidueSaving
public import SarnakK.MixedKKaiSubsets

/-!
# Separating the local factors dividing the public modulus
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

variable {p : ℕ} {a x : 𝓞 K}

def localBad (p : ℕ) (x : R) : ℝ :=
  if hp : p.Prime then
    let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    bad (reduceMod K p x)
  else 0

def prob (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    density (ModRing K p)
  else 0

def free (q Q : ℕ) := (sievePrimes Q).filter (fun p => ¬ p ∣ q)

def mainFactor (q : ℕ) (a : R) :=
  (dedekindZeta_residue K)⁻¹ * ∏ p ∈ q.primeFactors, primeModelFactor K a p

def normalizer (q Q : ℕ) (a : R) :=
  mainFactor q a * ∏ p ∈ free q Q, primeModelFactor K 1 p

theorem bad_range {S : Type} [CommRing S] [Fintype S] (x : S) :
    bad x ∈ Set.Icc (0:ℝ) 1 := by unfold bad; split <;> simp

theorem localBad_range (p : ℕ) (x : R) : localBad p x ∈ Set.Icc (0:ℝ) 1 := by
  unfold localBad
  split
  · rename_i hp
    let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    exact bad_range _
  simp

theorem prob_range (K : Type) [Field K] [NumberField K] (p : ℕ) :
    prob K p ∈ Set.Ico (0:ℝ) 1 := by
  unfold prob
  split
  · rename_i hp
    let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
    change density (ModRing K p) ∈ Set.Ico (0:ℝ) 1
    refine ⟨Finset.expect_nonneg fun x _ => (bad_range x).1,?_⟩
    exact (Finset.expect_lt_expect (fun x _ => (bad_range x).2)
      ⟨1,Finset.mem_univ _,by simp [bad]⟩).trans_eq (Fintype.expect_const _)

  simp

theorem prob_le (K : Type) [Field K] [NumberField K] (hp : p.Prime) :
    prob K p ≤ (Module.finrank ℚ K:ℝ)/p := by
  let _ : Fintype (ModRing K p) := @Fintype.ofFinite _ (modRing_finite K hp.pos)
  rw [prob,dite_eq_left hp]
  exact density_le hp (Kai.cast_zero K p) (card_modRing K p)

theorem factor_cancel (K : Type) [Field K] [NumberField K] (p : ℕ) :
    primeModelFactor K 1 p * (1-prob K p) = 1 := by
  have hn := (sub_pos.mpr (prob_range K p).2).ne'
  have he : primeModelFactor K 1 p = 1/(1-prob K p) := by
    by_cases hp : p.Prime <;> simp [primeModelFactor,prob,hp,bad]
  rw [he,div_mul_cancel₀ _ hn]

theorem factor_indicator (p : ℕ) (x : R) :
    primeModelFactor K x p = primeModelFactor K 1 p * (1-localBad p x) := by
  by_cases hp : p.Prime
  · simp only [primeModelFactor,localBad,dite_eq_left hp,map_one,bad,
      isUnit_one,not_true_eq_false,ite_false]
    ring
  simp [primeModelFactor,localBad,hp]

theorem factor_split (hq : 0 < q) (hQ : q ≤ Q) (x : R) :
    primeModel K Q x = mainFactor q x * ∏ p ∈ free q Q, primeModelFactor K x p := by
  have hp : (sievePrimes Q).filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hq.ne',Finset.mem_filter]
    exact ⟨fun h => ⟨(mem_sieve h.1).1,h.2⟩,fun ⟨h,hd⟩ =>
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_dvd hq hd).trans hQ)),h⟩,hd⟩⟩
  have hs : (∏ p ∈ sievePrimes Q, primeModelFactor K x p) =
      ∏ p ∈ Finset.range (Q+1), primeModelFactor K x p :=
    Finset.prod_subset (Finset.filter_subset _ _) fun p ht hn => by
      have hd : ¬p.Prime := fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
      simp [primeModelFactor,hd]
  rw [primeModel,←hs,← Finset.prod_filter_mul_prod_filter_not (sievePrimes Q)
    (fun p => p ∣ q),hp,←mul_assoc]
  rfl

theorem normalizer_bound (hq : 0 < q) (hQ : q ≤ Q) (a : R) :
    |normalizer q Q a| ≤ |primeModel K Q 1| := by
  rw [normalizer,factor_split hq hQ 1,abs_mul,abs_mul,mainFactor,mainFactor,abs_mul,abs_mul,
    Finset.abs_prod,Finset.abs_prod,Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ => primeModelFactor_unit K a p))
    (abs_nonneg _)) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem normalizer_main (q Q : ℕ) (a : R) :
    normalizer q Q a * (∏ p ∈ free q Q, (1-prob K p)) = mainFactor q a := by
  rw [normalizer,mul_assoc,←Finset.prod_mul_distrib]
  simp [factor_cancel]

theorem model_class (hq : 0 < q) (hQ : q ≤ Q) (hx : (q:R) ∣ x-a) :
    primeModel K Q x = normalizer q Q a * (∏ p ∈ free q Q, (1-localBad p x)) := by
  have he : mainFactor q x = mainFactor q a := by
    unfold mainFactor
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have heq : reduceMod K p x = reduceMod K p a := Ideal.Quotient.eq.mpr
      (Ideal.mem_span_singleton.mpr ((Nat.cast_dvd_cast hd).trans hx))
    simp only [primeModelFactor,dite_eq_left h,heq]
  rw [factor_split hq hQ,he,normalizer,mul_assoc,←Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun p _ => factor_indicator p x)

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
