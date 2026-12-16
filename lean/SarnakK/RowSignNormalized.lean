module

public import SarnakK.RowSignScale
public import SarnakK.RowSignResidue

/-!
# A full normalized batch inequality on the actual residue slices
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K] {p : 𝓞 K} {q N : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem sliceAverage_modulus [Fintype (ModRing K q)] [Fintype (LatticeClass p)]
    (e : Coordinates K) (hp : p ≠ 0) (hq : Ideal.absNorm (Ideal.span {p}) ∣ q)
    (hN : 2 * Ideal.absNorm (Ideal.span {p}) ≤ N) (hl : 2*N ≤ q) (hu : q ≤ 3*N)
    (n : ℕ) (f : 𝓞 K → ℂ) :
    sliceAverage (cube e N) p (n+1) f ≤
      ((6:ℝ)^dK)^(2^(n+1) : ℕ) * subgroupCube (List.replicate (n+1) (sliceProjection hq).ker)
        (extendZero (cube e N) (reduceMod K q).toAddMonoidHom f) := by
  let b (r : LatticeClass p) := reduceMod K q (sliceOrigin (cube e N) p r)
  have hb (r : LatticeClass p) : sliceProjection hq (b r) = r := sliceOrigin_mk (cube e N) p r
  rw [subgroupCube_coset_power _ b hb,Finset.mul_expect]
  refine Finset.expect_le_expect fun r _ => ?_
  unfold b
  rw [sliceExtend_eq hq (preservesDiff_cube e hl) hp]
  exact complexBoxUniformity_dense
    (sliceSupport_preserves hq (preservesDiff_cube e hl) hp r)
    (by positivity) (sliceSupport_dense e hp hq hN hu r) _ _

/-- In the small-product regime choose one common modulus in [2N,3N].
The rational primes below the chosen prime elements may coincide. -/
theorem sliceAverage_batch {ι : Type} [Fintype ι] {J n : ℕ} (hj : 0 < J)
    (e : Coordinates K) (P : ι → 𝓞 K) [∀ i, Fintype (LatticeClass (P i))]
    (hcard : Fintype.card ι = J^(n+1)) (hp : ∀ i, P i ≠ 0)
    (hc : Pairwise fun i j => IsCoprime (Ideal.span {P i}) (Ideal.span {P j}))
    (hN : 2 * (∏ i, Ideal.absNorm (Ideal.span {P i})) ≤ N)
    (f : 𝓞 K → ℂ) (hf : ∀ x ∈ cube e N, ‖f x‖ ≤ 1) :
    (𝔼 i, sliceAverage (cube e N) (P i) (n+1) f) ≤
      ((6:ℝ)^dK)^(2^(n+1) : ℕ) * (complexBoxUniformity (cube e N) (n+1) f ^ (2^(n+1) : ℕ) +
        ((n:ℝ)+1) / (J:ℝ)) := by
  let m (i : ι) := Ideal.absNorm (Ideal.span {P i})
  let D := ∏ i, m i
  have hD : 0 < D := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (hp i)))
  change 2*D ≤ N at hN
  let q := (2*N/D+1)*D
  have hq : 0 < q := Nat.mul_pos (Nat.succ_pos _) hD
  have hl : 2*N ≤ q := ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (2*N/D))).le
  have hu : q ≤ 3*N := by
    rw [show q = (2*N/D)*D+D by unfold q; rw [add_mul,one_mul]]
    have h := Nat.div_mul_le_self (2*N) D
    omega
  have hdiv (i : ι) : m i ∣ D := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have hQ (i : ι) : Ideal.absNorm (Ideal.span {P i}) ∣ q :=
    dvd_mul_of_dvd_right (hdiv i) _
  have hM (i : ι) : 2 * Ideal.absNorm (Ideal.span {P i}) ≤ N :=
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hD (hdiv i))).trans hN
  have := modRing_finite K hq
  let _ := Fintype.ofFinite (ModRing K q)
  have hb := subgroupCube_batch hj _ hcard (sliceProjection_batch P hQ hc)
    (extendZero (cube e N) (reduceMod K q).toAddMonoidHom f)
    (extendZero_norm_le f hf)
  refine (Finset.expect_le_expect fun i _ =>
    sliceAverage_modulus e (hp i) (hQ i) (hM i) hl hu n f).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (hb.trans (add_le_add_left
    (complexPower_extendZero_le (preservesDiff_cube e hl) n f) _)) (by positivity)

end SarnakK
