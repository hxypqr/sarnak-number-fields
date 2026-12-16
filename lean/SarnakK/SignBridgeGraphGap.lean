module

public import SarnakK.RaisingBridgeBoxFamily
public import SarnakK.RowBridgeInverse
public import SarnakK.SignBridgeGraphFibre

/-!
# A constant number of colours separates windows at any fixed multiple of their scale
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem floor_gap {x y R : ℝ} (hR : 0 < R) (hxy : R ≤ |x-y|) {n : ℕ}
    (h : (⌊x/R⌋ : ZMod n) = (⌊y/R⌋ : ZMod n)) :
    (n:ℝ)*R < |x-y| + R := by
  have ht (z : ℝ) : (⌊z/R⌋:ℝ)*R ≤ z ∧ z < (⌊z/R⌋:ℝ)*R + R := by
    refine ⟨(le_div_iff₀ hR).mp (Int.floor_le _),?_⟩
    simpa only [add_mul,one_mul] using (div_lt_iff₀ hR).mp (Int.lt_floor_add_one (z/R))
  obtain ⟨hx,hx'⟩ := ht x
  obtain ⟨hy,hy'⟩ := ht y
  let d := ⌊x/R⌋ - ⌊y/R⌋
  have hd : d ≠ 0 := by
    intro hzero
    have he := sub_eq_zero.mp hzero
    rw [he] at hx hx'
    exact hxy.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hdv : (n:ℤ) ∣ d := by
    apply (CharP.intCast_eq_zero_iff (ZMod n) n _).mp
    rw [show d = _ from rfl,Int.cast_sub,h,sub_self]
  have hn : (n:ℝ) ≤ |(d:ℝ)| := by
    have hp : n ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
      (by simpa using Int.natAbs_dvd_natAbs.mpr hdv)
    simpa using (Nat.cast_le (α := ℝ)).mpr hp
  apply (mul_le_mul_of_nonneg_right hn hR.le).trans_lt
  rw [← abs_of_pos hR,← abs_mul,abs_of_pos hR]
  unfold d
  rw [Int.cast_sub,sub_mul,abs_lt]
  constructor
  · linarith only [hx',hy,neg_le_abs (x-y)]
  · linarith only [hy',hx,le_abs_self (x-y)]

theorem embedding_inverse (e : Coordinates K) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 0 ≤ R → ∀ x y : 𝓞 K,
      (∀ φ : K →+* ℂ, ‖φ (x : K) - φ (y : K)‖ ≤ R) →
      ∀ j, |(e (x-y) j : ℝ)| ≤ A*R := by
  obtain ⟨A,hA,h⟩ := displacement_cube e
  refine ⟨A,hA,fun R hR x y hxy => (h R hR y x ?_).1⟩
  rw [← map_sub]
  apply arch_norm_le hR
  intro v
  change mixedEmbedding.normAtPlace v (mixedEmbedding K ((x-y : 𝓞 K) : K)) ≤ _
  rw [mixedEmbedding.normAtPlace_apply,← InfinitePlace.norm_embedding_eq,
    RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub]
  exact hxy _

end SarnakK.PrimeTransfer.MarkGraph
