module

public import SarnakK.KaiKResidueFactors
public import SarnakK.KaiKResidueCRT
public import SarnakK.KaiKResidueShift

/-!
# The sieve intersection estimate for every translated cube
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

def row (e : Coordinates K) (l q : ℕ) (z a : R) :=
  (cube e l).filter fun t => (q:R) ∣ (z+t)-a

def rowMean (K : Type) [Field K] [NumberField K] (l q : ℕ) :=
  (l:ℝ)^(Module.finrank ℚ K) * ((q:ℝ)^(Module.finrank ℚ K))⁻¹

theorem subset_period (e : Coordinates K) (z a : R) (hq : 0 < q) {A : Finset ℕ}
    (ha : A ⊆ free q Q) :
    (∑ t ∈ cube e (q*∏ i ∈ A, i),
      if (q:R) ∣ (z+t)-a then ∏ i ∈ A, localBad i (z+t) else 0) =
      ((↑(q*∏ i ∈ A, i : ℕ):ℝ)^dK)*((q:ℝ)^dK)⁻¹ * ∏ i ∈ A, prob K i := by
  have hp (i : ↥A) : i.val.Prime := (mem_sieve (Finset.mem_filter.mp (ha i.property)).1).1
  have hc (i : ↥A) : ¬ i.val ∣ q := (Finset.mem_filter.mp (ha i.property)).2
  let _ : ∀ i : ↥A, Fintype (ModRing K i.val) :=
    fun i => @Fintype.ofFinite _ (modRing_finite K (hp i).pos)
  let f (i : ↥A) (x : ModRing K i.val) := bad x
  have hf (i : ↥A) : (𝔼 x, f i x) = prob K i.val := by
    rw [prob,dite_eq_left (hp i)]
    rfl
  have he (x : R) : (∏ i : ↥A, f i (reduceMod K i.val x)) =
      ∏ i ∈ A, localBad i x := by
    refine Eq.trans ?_ (Finset.prod_attach A (fun i => localBad i x))
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [localBad,dite_eq_left (hp i)]
  have h₁ : (∏ i : ↥A, i.val) = ∏ i ∈ A, i := Finset.prod_attach A id
  have h₂ : (∏ i : ↥A, prob K i.val) = ∏ i ∈ A, prob K i := Finset.prod_attach A _
  simpa only [hf,he,h₁,h₂] using classes_sum e z a hq hp Subtype.val_injective hc f

theorem subset_bound (e : Coordinates K) (z a : R) (hn : 0 < N) (hl : l ≤ 2*N+1)
    (hq : 0 < q) {A : Finset ℕ} (ha : A ⊆ free q Q) :
    |(∑ x ∈ row e l q z a, ∏ i ∈ A, localBad i (z+x)) -
        rowMean K l q * (∏ i ∈ A, prob K i)| ≤
      2*21^dK * (N:ℝ)^dK * (↑(q*∏ i ∈ A, i : ℕ):ℝ) / N := by
  let f (x : R) := if (q:R) ∣ (z+x)-a then ∏ i ∈ A, localBad i (z+x) else 0
  have hf (x : R) : |f x| ≤ 1 := by
    unfold f
    split
    · rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_of_nonneg (localBad_range _ _).1]
      exact (localBad_range _ _).2
    simp
  have hm : 0 < q*∏ i ∈ A, i := Nat.mul_pos hq (Finset.prod_pos fun i hi =>
    (mem_sieve (Finset.mem_filter.mp (ha hi)).1).1.pos)
  rw [row,Finset.sum_filter,rowMean,mul_assoc]
  refine periodic_bound hn hm hl hf ?_
  intro x
  unfold f
  simp only [←add_assoc]
  rw [subset_period e (z+x) a hq ha,mul_assoc]

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
