module

public import SarnakK.SeedPacking

/-!
# The initial divisor mask at an integral box

The record is constructed on K so that the queries may be fractional.
The original divisors, the sites and the larger box of candidate queries
are integral. Only the residue and the public decoder enter the plan.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open NumberField Seed Finset
open scoped Classical BigOperators

variable {K I E : Type} [Field K] [NumberField K] [Fintype I] [Fintype E]
    {q : Ideal (𝓞 K)} {J : Finset K}

def integralIndex (x : K) : 𝓞 K := Function.invFun (fun a : 𝓞 K => (a : K)) x

theorem integralIndex_coe (x : 𝓞 K) : integralIndex (x : K) = x :=
  Function.leftInverse_invFun (IsFractionRing.injective (𝓞 K) K) x

def castWindow (a : I → 𝓞 K) : Finset K := univ.image fun i => (a i : K)

def goodSites (P : Finset (𝓞 K)) (b : 𝓞 K → 𝓞 K) (v : E → 𝓞 K)
    (z : 𝓞 K ⧸ q) (L : ℝ) : Finset E :=
  univ.filter fun i => L ≤ weakCount q P b (z + Ideal.Quotient.mk q (v i))

structure InitialBox (J : Finset K) (q : Ideal (𝓞 K)) (a : I → 𝓞 K) (v : E → 𝓞 K) where
  P : Finset (𝓞 K)
  nz : ∀ d ∈ P, d ≠ 0
  b : 𝓞 K → 𝓞 K
  μ : ℝ
  mass_pos : 0 < μ
  low : ℝ
  high : ℝ
  low_pos : 0 < low
  read : K → K → (↥J → Bool) → ℝ
  bound : ∀ i d f, |read i d f| ≤ 1

variable {a : I → 𝓞 K} {v : E → 𝓞 K} (D : InitialBox J q a v)

def InitialBox.plan (D : InitialBox J q a v) (z : 𝓞 K ⧸ q) : MaskPlan J (castWindow v) where
  window := castWindow a
  eligible := (goodSites D.P D.b v z D.low).image fun j => (v j : K)
  inside := image_mono (fun j => (v j : K)) (filter_subset _ _)
  divisors i := (hitsAt D.P z (integralIndex i)).image (fun d : 𝓞 K => (d : K))
  nz := by
    intro i d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    exact_mod_cast D.nz u (mem_filter.mp hu).1
  lower := D.low
  upper := D.high
  positive := D.low_pos
  c := D.μ⁻¹ / Fintype.card I
  nonneg := div_nonneg (inv_nonneg.mpr D.mass_pos.le) (Nat.cast_nonneg _)
  read := D.read
  bound := D.bound

theorem InitialBox.matches (z : 𝓞 K ⧸ q) :
    (D.plan z).record.matches (fun i => (a i : K))
      (fun i => firstWeight q D.P id D.μ D.low D.high
        (z + Ideal.Quotient.mk q (a i))) := by
  apply (D.plan z).matches D.P z a D.μ rfl _ rfl
  intro i
  simp only [plan,integralIndex_coe]

theorem InitialBox.count (z : 𝓞 K ⧸ q) (i : I) :
    (D.plan z).n (a i : K) = weakCount q D.P id (z + Ideal.Quotient.mk q (a i)) := by
  simp only [MaskPlan.n,plan,integralIndex_coe,cast_hits_card]

omit [NumberField K] in
theorem InitialBox.eligible (z : 𝓞 K ⧸ q) :
    ((D.plan z).record.eligible.card : ℝ) * D.low ≤
      ∑ i, weakCount q D.P D.b (z + Ideal.Quotient.mk q (v i)) :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show (D.plan z).record.eligible.card ≤
    (goodSites D.P D.b v z D.low).card from card_image_le)) D.low_pos.le).trans
      (eligible_size z v D.low)

theorem InitialBox.sum (ha : Function.Injective a) (z : 𝓞 K ⧸ q) :
    (∑ i ∈ (D.plan z).record.active, (D.plan z).record.ρ i) ≤
      D.μ⁻¹ / Fintype.card I * ∑ i, weakCount q D.P id (z + Ideal.Quotient.mk q (a i)) := by
  refine (D.plan z).sum_bound.trans_eq ?_
  change D.μ⁻¹ / Fintype.card I * (∑ i ∈ castWindow a, (D.plan z).n i) = _
  rw [castWindow,sum_image (cast_site_injective ha).injOn]
  simp_rw [D.count]

end SarnakK.Sampling
