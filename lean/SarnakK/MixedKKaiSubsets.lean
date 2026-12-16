module

public import SarnakK.MixedKKaiAverage
public import SarnakK.KaiKSurvive
public import SarnakK.KaiKSieveLog

/-!
# Sieve terms over marked corners in a fixed class
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m w : ℕ}
local notation "dK" => Module.finrank ℚ K


variable (e : Coordinates K) (w : ℕ) (S : Finset (Finset (Fin m))) (b : CubeSpace (𝓞 K) m)

theorem subset_error_shift (c : CubeSpace (𝓞 K) m) (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime)
    {N : ℕ} (hN : (classModulus w:ℝ)*↑(∏ p ∈ A, p)*(m+1) < N) :
    let U := latticeDomain K (centredBox e N) w b
    let V := volume.real (classBody e w b N)
    |(∑ x ∈ U, ∏ p ∈ A, (1 - survive K w S c p (modCube K p x))) -
      V * (∏ p ∈ A, a K w S c p)| ≤
      V * (loss dK m * ((classModulus w:ℝ)*↑(∏ p ∈ A, p)) / N) := by
  intro U V
  let : ∀ p : ↥A, Fintype (ModRing K p.val) :=
    fun p => @Fintype.ofFinite _ (modRing_finite K (hp p.val p.property).pos)
  let f (p : ↥A) (y : CubeSpace (ModRing K p.val) m) := 1 - survive K w S c p.val y
  have hf (p : ↥A) (y) : |f p y| ≤ 1 := by
    obtain ⟨hl,hu⟩ := survive_mem K w S c p.val y
    rw [show f p y = _ from rfl,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ hl
  have hprod : (∏ p : ↥A, p.val) = ∏ p ∈ A, p := Finset.prod_attach A id
  have hr : (classModulus w:ℝ)*↑(∏ p : ↥A, p.val)*(m+1) < N := by
    rw [hprod]
    exact hN
  have h := independent_error (p:=fun p : ↥A => p.val)
    (fun p => hp p.val p.property) Subtype.val_injective e b hr f hf
  have he (p : ↥A) : (𝔼 y, f p y) = a K w S c p.val :=
    (a_prime K w S c (hp p.val p.property)).symm
  have hy (x : CubeSpace (𝓞 K) m) :
      (∏ p : ↥A, f p (modCube K p.val x)) =
      ∏ p ∈ A, (1 - survive K w S c p (modCube K p x)) :=
    Finset.prod_attach A (fun p => 1 - survive K w S c p (modCube K p x))
  simpa only [hy,he,hprod,show (∏ p : ↥A, a K w S c p.val) =
    ∏ p ∈ A, a K w S c p from Finset.prod_attach A (a K w S c)] using h

theorem subset_error (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime)
    {N : ℕ} (hN : (classModulus w:ℝ)*↑(∏ p ∈ A, p)*(m+1) < N) :
    let U := latticeDomain K (centredBox e N) w b
    let V := volume.real (classBody e w b N)
    |(∑ x ∈ U, ∏ p ∈ A, (1 - survive K w S b p (modCube K p x))) -
      V * (∏ p ∈ A, a K w S b p)| ≤
      V * (loss dK m * ((classModulus w:ℝ)*↑(∏ p ∈ A, p)) / N) :=
  subset_error_shift e w S b b A hp hN

def sievePrimes (Q : ℕ) := (Finset.range (Q+1)).filter Nat.Prime

theorem mem_sieve {p Q : ℕ} (h : p ∈ sievePrimes Q) : p.Prime ∧ p ≤ Q :=
  ⟨(Finset.mem_filter.mp h).2,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)⟩

theorem subset_modulus {Q k : ℕ} (hw : (classModulus w:ℝ) ≤ Q+2)
    {A : Finset ℕ} (hA : A ⊆ sievePrimes Q) (hk : A.card ≤ k) :
    (classModulus w:ℝ)*↑(∏ p ∈ A, p) ≤ ((Q:ℝ)+2)^(k+1) := by
  rw [Nat.cast_prod,pow_succ']
  apply mul_le_mul hw _ (by positivity) (by positivity)
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp => (show (p:ℝ) ≤ Q by exact_mod_cast (mem_sieve (hA hp)).2).trans
      (show (Q:ℝ) ≤ Q+2 by linarith))) ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (by linarith) hk

theorem sieved_error_shift (c : CubeSpace (𝓞 K) m) {N Q k : ℕ} (hw : (classModulus w:ℝ) ≤ Q+2)
    (hN : ((Q:ℝ)+2)^(k+1)*(m+1) < N) :
    let U := latticeDomain K (centredBox e N) w b
    let V := volume.real (classBody e w b N)
    let P := sievePrimes Q
    |(∑ x ∈ U, ∏ p ∈ P, survive K w S c p (modCube K p x)) -
      V * (∏ p ∈ P, (1 - a K w S c p))| ≤
      V * (loss dK m * (((Q:ℝ)+2)^(2*k+1)/N) +
        2 * Real.exp (2 * ∑ p ∈ P, a K w S c p) / (2:ℝ)^k) := by
  intro U V P
  let f (p : ℕ) (x : CubeSpace (𝓞 K) m) := 1 - survive K w S c p (modCube K p x)
  have hf (p : ℕ) (_ : p ∈ P) (x) (_ : x ∈ U) : f p x ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := survive_mem K w S c p (modCube K p x)
    exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩
  have hV : 0 ≤ V := measureReal_nonneg
  have hL := loss_nonneg dK m
  let E := V * (loss dK m * ((Q:ℝ)+2)^(k+1)/N)
  have hE : 0 ≤ E := by unfold E; positivity
  have h (A : Finset ℕ) (hA : A ⊆ P) (hk : A.card ≤ k) :
      |(∑ x ∈ U, ∏ p ∈ A, f p x) - V * (∏ p ∈ A, a K w S c p)| ≤ E := by
    have hu := subset_modulus w hw hA hk
    refine (subset_error_shift e w S b c A (fun _ hp => (mem_sieve (hA hp)).1)
      ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (m:ℝ)+1)).trans_lt hN)).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hL) (by positivity)) hV
  have hs := KaiSieve.sieve U P f (a K w S c) hV hE k hf (fun p _ => a_mem K w S c p) h
  have hc : (P.card:ℝ)+1 ≤ Q+2 := by
    have h' : P.card ≤ Q+1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact_mod_cast (by omega : P.card + 1 ≤ Q + 2)
  simp only [f,sub_sub_cancel,zpow_neg,zpow_natCast] at hs
  refine hs.trans ((add_le_add_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hc k) hE) _).trans ?_)
  unfold E
  rw [show 2*k+1 = k+(k+1) by omega,pow_add]
  exact le_of_eq (by ring)

theorem sieved_error {N Q k : ℕ} (hw : (classModulus w:ℝ) ≤ Q+2)
    (hN : ((Q:ℝ)+2)^(k+1)*(m+1) < N) :
    let U := latticeDomain K (centredBox e N) w b
    let V := volume.real (classBody e w b N)
    let P := sievePrimes Q
    |(∑ x ∈ U, ∏ p ∈ P, survive K w S b p (modCube K p x)) -
      V * (∏ p ∈ P, (1 - a K w S b p))| ≤
      V * (loss dK m * (((Q:ℝ)+2)^(2*k+1)/N) +
        2 * Real.exp (2 * ∑ p ∈ P, a K w S b p) / (2:ℝ)^k) :=
  sieved_error_shift e w S b b hw hN

theorem classModulus_zero : classModulus 0 = 1 := by
  refine Finset.prod_eq_one ?_
  intro p _
  have hp : p.val < 1 := Finset.mem_range.mp (Finset.mem_filter.mp p.property).1
  have := (small_prime p).two_le
  omega

theorem a_singleton (K : Type) [Field K] [NumberField K] {m : ℕ}
    (b : CubeSpace (𝓞 K) m) (v : Finset (Fin m)) {p : ℕ} [Fintype (ModRing K p)]
    (hp : p.Prime) :
    a K 0 {v} b p = density (ModRing K p) := by
  rw [a_prime K 0 {v} b hp]
  simp only [survive_prime K 0 {v} b hp,classModulus_zero,Nat.cast_one,one_smul,
    Finset.prod_singleton,sub_sub_cancel]
  refine Eq.trans ?_ (form_uniform v bad)
  exact Fintype.expect_equiv (Equiv.addLeft (modCube K p b)) _ _ fun _ => rfl

end SarnakK.PrimeClasses.Kai
