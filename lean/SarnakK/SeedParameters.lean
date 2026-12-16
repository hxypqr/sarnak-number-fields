module

public import SarnakK.SeedPeriod
public import SarnakK.SeedOutput

/-!
# Cut parameters for an actual product seed

Once the sizes and cutoffs are chosen, the two errors in the initial
construction use the same scalar lower-tail estimate. Unit corrections
and the fractional query locations do not enter that estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SarnakK.Seed
open NumberField Finset OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

abbrev ProductData.primeIdeal (D : ProductData K) := primeAt (D.S ∪ D.L)

structure CutData (D : ProductData K) where
  μpos : 0 < D.mass
  U : ℝ
  V : ℝ
  t : ℝ
  j : ℕ
  k : ℕ
  N : ℕ
  atom : ℝ
  pos : 0 < U
  ordered : U ≤ V
  dev : 0 < t
  large : 0 < N
  small_atom : ∀ i ∈ D.S, invNorm i ≤ atom
  lower : (j:ℝ) + t ≤ (∑ i ∈ D.S, invNorm i) - D.m * atom
  upper : (∑ i ∈ D.S, invNorm i) + t ≤ k
  high : (((D.m+k).choose D.m * (1+N) : ℕ) : ℝ) ≤ V

variable {D : ProductData K} (C : CutData D) (η : ProductIndex K → (𝓞 K)ˣ)

def CutData.seed : SeedFamily K where
  q := D.period η
  ne := D.period_ne η
  P := D.family η
  resolves := D.resolves η
  nonzero := D.family_ne η
  mass := D.mass
  mass_eq := D.mass_eq η
  pos := C.μpos
  low := C.U
  high := C.V
  low_pos := C.pos
  ordered := C.ordered

def CutData.lowerError : ℝ := lowerLoss D.S D.primeIdeal D.m C.j C.t C.U D.mass
def CutData.upperError : ℝ :=
  (∑ i ∈ D.S, invNorm i) / C.t^2 + (∑ i ∈ D.L, invNorm i) / C.N

theorem ProductData.prime_weight (D : ProductData K) {i : 𝓞 K} (hi : i ∈ D.S ∪ D.L) :
    (Ideal.absNorm (D.primeIdeal i) : ℝ)⁻¹ = invNorm i := by
  rw [ProductData.primeIdeal,primeAt,ite_eq_left hi,invNorm]

theorem ProductData.mass_small (D : ProductData K) :
    primeMass D.S D.primeIdeal = ∑ i ∈ D.S, invNorm i :=
  sum_congr rfl fun _ hi => D.prime_weight (mem_union_left _ hi)

theorem ProductData.mass_large (D : ProductData K) :
    primeMass D.L D.primeIdeal = ∑ i ∈ D.L, invNorm i :=
  sum_congr rfl fun _ hi => D.prime_weight (mem_union_right _ hi)

theorem CutData.atom_bound (i : 𝓞 K) (hi : i ∈ D.S) :
    (Ideal.absNorm (D.primeIdeal i) : ℝ)⁻¹ ≤ C.atom :=
  (D.prime_weight (mem_union_left _ hi)).trans_le (C.small_atom i hi)

set_option maxHeartbeats 2000000 in
theorem CutData.mass_loss [Fintype (𝓞 K ⧸ D.period η)] :
    1 - (𝔼 z, firstWeight (D.period η) (D.family η) id D.mass C.U C.V z) ≤
      C.lowerError + C.upperError := by
  have h := (D.actualLabels η).density (D.period_ne η) (D.prime_le η) (D.prime_le η)
    (fun _ hi => D.at_prime (mem_union_left _ hi))
    (fun _ hi => D.at_prime (mem_union_right _ hi))
    (fun _ hi _ hj => D.at_coprime (mem_union_left _ hi) (mem_union_left _ hj))
    (fun _ hi _ hj => D.at_coprime (mem_union_right _ hi) (mem_union_right _ hj))
    (D.resolves η) (D.family_ne η) (D.mass_eq η) C.μpos C.dev C.pos.le C.ordered
    C.large (k := C.k) (by simpa only [← D.mass_small] using C.upper) C.high C.atom_bound
    (j := C.j) (by simpa only [← D.mass_small] using C.lower)
  unfold CutData.upperError
  rw [← D.mass_small,← D.mass_large]
  exact h

set_option maxHeartbeats 2000000 in
theorem CutData.deletion_loss [Fintype (𝓞 K ⧸ (C.seed η).q)]
    {J : Finset K} (v : ↥J → 𝓞 K) :
    (C.seed η).deleted (D.weak η) (fun d j => D.weak η d * v j) ≤ J.card * C.lowerError := by
  let _ : Fintype (𝓞 K ⧸ D.period η) := ‹Fintype (𝓞 K ⧸ (C.seed η).q)›
  have h := (D.actualLabels η).deletions (D.period_ne η) (D.prime_le η)
    (fun _ hi => D.at_prime (mem_union_left _ hi))
    (fun _ hi _ hj => D.at_coprime (mem_union_left _ hi) (mem_union_left _ hj))
    (D.resolves η) (D.family_ne η) (D.mass_eq η) C.μpos C.dev C.pos.le C.atom_bound
    (j := C.j) (by simpa only [← D.mass_small] using C.lower)
    D.denom_coprime D.at_avoid (D.weak η) v (D.weak_eq η)
  rw [Fintype.card_coe] at h
  exact h

end SarnakK.Seed
