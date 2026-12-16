module

public import SarnakK.SignBridgeCross
public import SarnakK.RaisingBridgeMoments

/-!
# The auxiliary probability law used by prime dilation

The row fluctuation is the actual first ordered mass minus one.
The same reciprocal weights give both the inverse-mass cap in
the diagonal estimate and a constant cap in the collision estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open PrimeTransfer
open scoped Classical BigOperators NumberField

variable {K : Type} [Field K] [NumberField K]
    {P : Finset (𝓞 K)} {D V : Type}

def bandWeights (P : Finset (𝓞 K)) (i : ↥P) : ℝ := primeWeight P i.val

theorem bandWeights_sum (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    ∑ i : ↥P, bandWeights P i = 1 := by
  simpa only [bandWeights,Finset.sum_coe_sort] using primeWeight_sum hne hp

theorem bandWeights_nonneg (P : Finset (𝓞 K)) (i : ↥P) : 0 ≤ bandWeights P i :=
  primeWeight_nonneg _ _

theorem bandWeights_uniform (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (i : ↥P) : |(Fintype.card ↥P : ℝ) * bandWeights P i| ≤ 2 := by
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (bandWeights_nonneg _ _)),
    Fintype.card_coe,mul_comm]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))).mp
    (primeWeight_card hne hp hsize _ i.property)

variable (p : D → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)] (t : ↥P → D)
    (ht : ∀ i, p (t i) = Ideal.span {i.val})

include ht in
theorem bandWeights_cap (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (i : ↥P) :
    bandWeights P i * Fintype.card (𝓞 K ⧸ p (t i)) = (realMass P)⁻¹ := by
  have hn : (Ideal.absNorm (Ideal.span {i.val}) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hp _ i.property).ne_zero)
  rw [ideal_quotient_card,ht,bandWeights,primeWeight,OrdinaryLaw.mass,mul_inv_rev,
    mul_comm ((Ideal.absNorm (Ideal.span {i.val}) : ℝ)⁻¹),mul_assoc,inv_mul_cancel₀ hn,mul_one]

include ht in
theorem bandSite_ordered (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (v : V → 𝓞 K) (n : 𝓞 K) (x : V) :
    (bandSite p (fun y => -v y) t (bandWeights P) n x : ℂ) =
      orderedMass P 1 (n + v x) - 1 := by
  let q := fun i y => Ideal.Quotient.mk (p i) (-v y)
  have h (i : ↥P) :
      bandWeights P i * rowMark q (t i) (Ideal.Quotient.mk (p (t i)) n) x =
        if i.val ∣ n + v x then (realMass P)⁻¹ else 0 := by
    have hi : q (t i) x = Ideal.Quotient.mk (p (t i)) n ↔ i.val ∣ n + v x := by
      rw [eq_comm,Ideal.Quotient.eq,sub_neg_eq_add,ht,Ideal.mem_span_singleton]
    rw [rowMark,hi,mul_ite,bandWeights_cap p t ht hp,mul_zero]
  unfold bandSite publicBand fluctuation
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,bandWeights_sum hne hp,Complex.ofReal_sub,
    Complex.ofReal_one]
  refine congrArg (· - 1) ?_
  rw [Complex.ofReal_sum]
  simp only [orderedMass,← Finset.sum_coe_sort P]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i]
  split <;> simp only [Complex.ofReal_inv,realMass_cast,one_div,Complex.ofReal_zero]

end SarnakK.OrdinaryLaw
