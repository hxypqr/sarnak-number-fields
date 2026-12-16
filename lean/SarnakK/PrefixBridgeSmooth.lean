module

public import SarnakK.PrefixBridgeFrame
public import SarnakK.BallSupply

/-!
# Separating the top primes from the public prefix

Control the norms of individual prime factors of the seed period.
The corresponding fact for the cell period already follows from
the bound on path ideals, irrespective of the size of that period.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def PrefixSmooth (q : Ideal (𝓞 K)) (X : ℝ) : Prop :=
  ∀ p : Ideal (𝓞 K), Prime p → p ∣ q → (Ideal.absNorm p : ℝ) ≤ X

variable {q r p : Ideal (𝓞 K)} {X : ℝ}

theorem prefixSmooth_of_norm (hq : q ≠ ⊥) (h : (Ideal.absNorm q : ℝ) ≤ X) : PrefixSmooth q X := by
  intro t _ ht
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq)
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hn (map_dvd Ideal.absNorm ht))).trans h

theorem PrefixSmooth.inf (hq : PrefixSmooth q X) (hr : PrefixSmooth r X) :
    PrefixSmooth (q ⊓ r) X := by
  intro t ht h
  have hd : t ∣ q*r := h.trans (Ideal.dvd_iff_le.mpr Ideal.mul_le_inf)
  exact (ht.dvd_or_dvd hd).elim (hq t ht) (hr t ht)

theorem PrefixSmooth.all {ι : Type} [Fintype ι] (P : ι → Ideal (𝓞 K))
    (h : ∀ i, PrefixSmooth (P i) X) : PrefixSmooth (⨅ i, P i) X := by
  intro t ht hd
  have he : ∏ i, P i ≤ ⨅ i, P i := by
    refine le_iInf fun i => Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem P (Finset.mem_univ i))
  obtain ⟨i,_,hi⟩ := (ht.dvd_finsetProd_iff P).mp (hd.trans (Ideal.dvd_iff_le.mpr he))
  exact h i t ht hi

theorem PrefixSmooth.across (hq : PrefixSmooth q X) (hp : Prime p)
    (hx : X < (Ideal.absNorm p : ℝ)) : IsCoprime q p := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra hn
  have he := ((Ideal.isPrime_of_prime hp).isMaximal_of_ne_bot hp.ne_zero).eq_of_le hn le_sup_right
  exact hx.not_ge (hq p hp (Ideal.dvd_iff_le.mpr (le_sup_left.trans he.ge)))

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, Nontrivial (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)

theorem PrefixFrame.period_smooth (h : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ X) :
    PrefixSmooth (⨅ i, P i) X :=
  PrefixSmooth.all P fun i => prefixSmooth_of_norm (F.nz i) (F.label_le h i)

theorem PrefixFrame.top_coprime (A₀ : BallSupply K) {N : ℕ}
    (hq : PrefixSmooth F.c X) (h : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ X)
    (hs : X < 3/4 * (N : ℝ)^dK) :
    (∀ p ∈ A₀.T N, IsCoprime F.c (Ideal.span {p})) ∧
      (∀ p ∈ A₀.T N, IsCoprime (⨅ t, P t) (Ideal.span {p})) := by
  have hu (q : Ideal (𝓞 K)) (hr : PrefixSmooth q X) (b) (hb : b ∈ A₀.T N) :
      IsCoprime q (Ideal.span {b}) :=
    hr.across (A₀.bounds N b hb).1 (hs.trans_le (A₀.bounds N b hb).2.1)
  exact ⟨hu _ hq,hu _ (F.period_smooth h)⟩

end SarnakK.OrdinaryLaw
