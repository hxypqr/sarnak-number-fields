module

public import SarnakK.HeckeBridgeSize
public import SarnakK.PairForms
public import SarnakK.HeckeBridgeTower

/-!
# Uniform modular inverses for every period of a bounded rational factor
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

open Hecke OrdinaryLaw

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)
variable {e : Coordinates K} {p : 𝓞 K} {q L H N : ℕ}

def ResidueInverse (p : 𝓞 K) (q : ℕ) (a : 𝓞 K) : Prop :=
  reduceMod K q (a*p) = 1

theorem period_coprime (hp : Prime (Ideal.span {p})) (hq : 0 < q)
    (hsize : q^dK < Ideal.absNorm (Ideal.span {p})) : IsCoprime p (q:𝓞 K) := by
  apply (Ideal.isCoprime_span_singleton_iff _ _).mp
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra h
  have he := ((Ideal.isPrime_of_prime hp).isMaximal_of_ne_bot hp.ne_zero).eq_of_le h le_sup_left
  have hle : Ideal.span {(q:𝓞 K)} ≤ Ideal.span {p} := le_sup_right.trans he.ge
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) hd)) hsize

theorem period_inverse (hp : Prime (Ideal.span {p})) (hq : 0 < q)
    (hsize : q^dK < Ideal.absNorm (Ideal.span {p})) : ∃ a, ResidueInverse p q a := by
  obtain ⟨a,b,he⟩ := period_coprime hp hq hsize
  have hm : reduceMod K q (q:𝓞 K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hh := congrArg (reduceMod K q) he
  rw [map_add,map_mul _ b,hm,mul_zero,add_zero,map_one] at hh
  exact ⟨a,hh⟩

theorem ResidueInverse.left {a : 𝓞 K} (h : ResidueInverse p q a) (b t : 𝓞 K) :
    reduceMod K q (a*(b+p*t-b)) = reduceMod K q t := by
  rw [add_sub_cancel_left,← mul_assoc,map_mul _ (a*p),show reduceMod K q (a*p) = 1 from h,one_mul]

theorem inverses_tower (K : Type) [Field K] [NumberField K]
    {u : ℕ → ℕ} (hu : TowerBound u) :
    ∃ T : ℕ → ℕ, TowerBound T ∧ ∀ m i, T m ≤ i →
      ∀ {A : BallSupply K} {P : Finset (𝓞 K)} {ξ c : ℝ}, A.Cell i ξ c P →
      ∀ p ∈ P, ∀ q : ℕ, 0 < q → q ≤ u m → ∃ a, ResidueInverse p q a := by
  refine ⟨_,(TowerBound.const 2).mul (hu.pow (Module.finrank ℚ K)),?_⟩
  intro m i hi A P ξ c h p hp q hq hqu
  apply period_inverse (h.prime p hp) hq
  have hd : 0 < (Module.finrank ℚ K) := Module.finrank_pos
  have h₁ : 2 * q^(Module.finrank ℚ K) < (2^i:ℕ)^(Module.finrank ℚ K) := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqu (Module.finrank ℚ K))).trans_lt
      ((hi.trans_lt Nat.lt_two_pow_self).trans_le (Nat.le_self_pow hd.ne' _))
  have h₂ : 2 * (q:ℝ)^(Module.finrank ℚ K) < ((2^i:ℕ):ℝ)^(Module.finrank ℚ K) := by exact_mod_cast h₁
  have h₃ := (A.bounds _ p (h.1 hp)).2.1
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow]
  linarith only [h₂,h₃,pow_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (Module.finrank ℚ K)]

end SarnakK.PrimeTransfer.MarkWave
