module

public import SarnakK.HeckeBridgeHits
public import SarnakK.BallCodes
public import SarnakK.IdealPair
public import SarnakK.MarkedJensen
public import SarnakK.MarkSquare

/-!
# The residue model for an actual prime band

The row weight is the reciprocal principal norm divided by the
reciprocal mass of the band. After multiplying by the alphabet size
its value is independent of the individual prime.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {V : Type}

def bandSite (P : Finset (𝓞 K)) (v : V → 𝓞 K) (p : ↥P) (i : V) :
    𝓞 K ⧸ principalRow P p :=
  Ideal.Quotient.mk _ (v i)

def bandStart (P : Finset (𝓞 K)) (x : 𝓞 K) (p : ↥P) :
    𝓞 K ⧸ principalRow P p :=
  -Ideal.Quotient.mk _ x

omit [NumberField K] in
theorem band_hit (P : Finset (𝓞 K)) (v : V → 𝓞 K) (p : ↥P) (i : V) (x : 𝓞 K) :
    bandStart P x p = bandSite P v p i ↔ x + v i ∈ principalRow P p := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,bandStart,bandSite,neg_eq_iff_add_eq_zero]

variable {P : Finset (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ principalRow P i)]

theorem band_weight (p : ↥P) :
    primeWeight P p.val * (Fintype.card (𝓞 K ⧸ principalRow P p) : ℝ) =
      (realMass P)⁻¹ := by
  have hn : (Fintype.card (𝓞 K ⧸ principalRow P p) : ℝ) ≠ 0 := by positivity
  change (realMass P * (Ideal.absNorm (principalRow P p) : ℝ))⁻¹ * _ = _
  rw [← ideal_quotient_card,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ hn,one_mul]

theorem band_model (v : V → 𝓞 K) (i : V) (x : 𝓞 K) :
    orderedMass P 1 (x + v i) =
      (localMark (bandSite P v) (fun p => primeWeight P p.val) (bandStart P x) i : ℂ) := by
  rw [orderedMass_one_eq_weightedMark,weightedMark,← Finset.sum_coe_sort,
    localMark,mixture,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (if x + v i ∈ principalRow P p then (((realMass P)⁻¹ : ℝ) : ℂ) else (0 : ℂ)) =
    ((primeWeight P p.val * (if bandStart P x p = bandSite P v p i then
      (Fintype.card (𝓞 K ⧸ principalRow P p) : ℝ) else 0) : ℝ) : ℂ)
  rw [band_hit]
  split
  · rw [band_weight]
  · simp

theorem short_band (v : V → 𝓞 K) (hv : Function.Injective v)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hdiam : ∀ p : ↥P, ∀ i j, Ideal.absNorm (Ideal.span {v i - v j}) <
      Ideal.absNorm (principalRow P p)) :
    ShortBand (bandSite P v) (fun p => primeWeight P p.val) (realMass P)⁻¹ := by
  refine ⟨?_,fun p => primeWeight_nonneg _ _,fun p => (band_weight p).le,?_⟩
  · rw [Finset.sum_coe_sort P (primeWeight P)]
    exact primeWeight_sum hne hp
  intro p i j he
  apply hv
  by_contra h
  have hmem : v i - v j ∈ principalRow P p := Ideal.Quotient.eq.mp he
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have hpos : 0 < Ideal.absNorm (Ideal.span {v i - v j}) := by
    rw [Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]
    exact sub_ne_zero.mpr h
  exact (hdiam p i j).not_ge (Nat.le_of_dvd hpos hdiv)

end SarnakK.PrimeTransfer
