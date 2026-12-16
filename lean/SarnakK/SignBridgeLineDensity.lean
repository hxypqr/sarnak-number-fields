module

public import SarnakK.SignBridgeLineLower

/-!
# Nonnegative extension from selected primes to all principal prime powers
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology DifferenceLaw

variable {K : Type} [Field K] [NumberField K]

variable {A : BallSupply K} {e : Coordinates K} {P : Finset (𝓞 K)}
    {k i j h N s : ℕ} {ξ c L : ℝ}

theorem density_comparison [∀ d, Fintype (PrimeAlphabet P d)]
    [Fintype (ModRing K (period N))]
    (hi : 1 ≤ i) (hc : A.Cell i ξ c P) (hs : 0 < s) (hk : 0 < k)
    {B : Finset (𝓞 K)} (hb : P ⊆ B) (hL : 0 < L)
    {f : 𝓞 K → ℂ} (hf : ∀ x ∈ cube e N, ‖f x‖ ≤ 1)
    (hl : ∀ p : ↥P, sliceAverage (cube e N) p.val s f ≤ L * lineTest e N j s hk f p.val) :
    ratio K i * P.card * (𝔼 p : ↥P, sliceAverage (cube e N) p.val s f) ≤
      L / (Real.log (3/2)/2) * lineMean e B (2^i) N j s hk f := by
  have := hc.2.1.to_subtype
  have hn : 0 < (Fintype.card ↥P:ℝ) := by positivity
  let Z := lineTest e N j s hk f
  have hz (α) : 0 ≤ Z α := lineTest_nonneg hs hk hf α
  have hb' : 0 < Real.log (3/2)/2 := half_pos (Real.log_pos (by norm_num))
  rw [← Fintype.card_coe P,Fintype.expect_eq_sum_div_card,mul_assoc,mul_div_cancel₀ _ hn.ne',
    lineMean,ratio,div_mul_eq_mul_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f := fun α => principalMangoldt α * Z α) hb
      (fun α _ _ => mul_nonneg (principalMangoldt_nonneg _) (hz α))) (by positivity))
  rw [← Finset.sum_coe_sort P (fun α => principalMangoldt α * Z α),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have hm : (Real.log (3/2)/2) * ((i:ℝ)+1) ≤ principalMangoldt p.val := by
    rw [principalMangoldt_prime (hc.prime _ p.property)]
    exact log_prime_lower A hi (hc.1 p.property)
  refine (mul_le_mul_of_nonneg_left (hl p) (by positivity : 0 ≤ (i:ℝ)+1)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm (hz _)) (by positivity : 0 ≤ L / (Real.log (3/2)/2)))
  change ((i:ℝ)+1) * (L * Z p.val) ≤ _
  exact le_of_eq (by field_simp)

theorem line_detection {η t a : ℝ} [∀ d, Fintype (PrimeAlphabet P d)]
    [Fintype (ModRing K (period N))] {S : Set (𝓞 K → ℂ)} {l : ℕ}
    (hi : 1 ≤ i) (hc : A.Cell i ξ c P) (hs : 0 < s) (hk : 0 < k)
    {B : Finset (𝓞 K)} (hb : P ⊆ B) (hL : 0 < L)
    (ha : 0 < a) (hη : 0 < η) (ht : 0 < t)
    (hlocal : LocalProbe e S l P N s t η)
    {F : ↥(cube e N) → ℂ} (hF : unit F)
    (hm : t/8 < a * density (ratio K i) (strong (cubeClasses e P N) (cutRows e S l P N) F (t/8)))
    (hl : ∀ p : ↥P, sliceAverage (cube e N) p.val s (extendWord F) ≤
      L * lineTest e N j s hk (extendWord F) p.val) :
    1 ≤ (8 * a * (L / (Real.log (3/2)/2)) * η⁻¹ * t⁻¹) *
      lineMean e B (2^i) N j s hk (extendWord F) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hd := density_comparison hi hc hs hk hb hL (extendWord_unit hF) hl
  have hu := (mul_le_mul_of_nonneg_left ((hlocal.density_bound
    (ratio_pos (K:=K) i).le hF).trans hd) ha.le)
  have hv := mul_lt_mul_of_pos_left hm hη
  rw [mul_left_comm η a] at hv
  have hw := hv.trans_le hu
  generalize (L / (Real.log (3/2)/2)) = Z at hw ⊢
  field_simp
  linarith only [hw]

end SarnakK.PrimeTransfer.MarkWave.Short
