module

public import SarnakK.HeckeBridgeResidues
public import SarnakK.IdealLaw

/-!
# Period and fibre differences for the joint band profile

For an aligned family x = z + h y, equal residue profiles force the
difference of the grid indices y into the full joint ideal. This uses
the invertibility of h at each prime separately.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def bandPeriod (P Q : Finset (𝓞 K)) : Ideal (𝓞 K) :=
  (⨅ p, principalRow P p) ⊓ ⨅ q, principalRow Q q

abbrev BandSpace (P : Finset (𝓞 K)) := (p : ↥P) → 𝓞 K ⧸ principalRow P p

theorem period_card {P Q : Finset (𝓞 K)}
    [∀ p, Fintype (𝓞 K ⧸ principalRow P p)]
    [∀ q, Fintype (𝓞 K ⧸ principalRow Q q)]
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑Q)
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) :
    Fintype.card (BandSpace P × BandSpace Q) = Ideal.absNorm (bandPeriod P Q) := by
  have hcop (q : ↥Q) : IsCoprime (⨅ p, principalRow P p) (principalRow Q q) := by
    refine (IdealLaw.coprime_all _ _ ?_).symm
    intro p
    exact prime_ideal_coprime (Ideal.isPrime_of_prime (hQ q.val q.property))
      (hQ q.val q.property).ne_zero (Ideal.isPrime_of_prime (hP p.val p.property))
      (hP p.val p.property).ne_zero (hd _ p.property _ q.property)
  let e : (𝓞 K ⧸ bandPeriod P Q) ≃ BandSpace P × BandSpace Q :=
    (IdealLaw.crt _ (principalRow Q) hcop (principal_primes_coprime Q hQ hj)).trans
      (Equiv.prodCongr (Ideal.quotientInfRingEquivPiQuotient (principalRow P)
        (principal_primes_coprime P hP hi)).toEquiv (Equiv.refl _))
  let _ : Fintype (𝓞 K ⧸ bandPeriod P Q) := Fintype.ofEquiv _ e.symm
  exact (Fintype.card_congr e).symm.trans (ideal_quotient_card _)

theorem away_of_small (h : 𝓞 K) (hh : h ≠ 0) {I : Ideal (𝓞 K)}
    (hsize : Ideal.absNorm (Ideal.span {h}) < Ideal.absNorm I) : h ∉ I := by
  intro hm
  have hp : 0 < Ideal.absNorm (Ideal.span {h}) := by
    rw [Nat.pos_iff_ne_zero,Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]
    exact hh
  exact hsize.not_ge (Nat.le_of_dvd hp
    (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)))

theorem band_fibre {P : Finset (𝓞 K)}
    (hP : ∀ p ∈ P, Prime (Ideal.span {p}))
    {h : 𝓞 K} (hh : ∀ p, h ∉ principalRow P p) {x y z : 𝓞 K}
    (he : bandStart P (z + h*x) = bandStart P (z + h*y)) :
    x - y ∈ ⨅ p, principalRow P p := by
  rw [Submodule.mem_iInf]
  intro p
  have he' := congrFun he p
  rw [bandStart,bandStart,neg_inj,Ideal.Quotient.eq,add_sub_add_left_eq_sub,← mul_sub] at he'
  exact ((Ideal.isPrime_of_prime (hP p.val p.property)).mem_or_mem he').resolve_left (hh p)

theorem pair_fibre {P Q : Finset (𝓞 K)}
    (hP : ∀ p ∈ P, Prime (Ideal.span {p})) (hQ : ∀ q ∈ Q, Prime (Ideal.span {q}))
    {h : 𝓞 K} (hh : ∀ p, h ∉ principalRow P p) (hk : ∀ q, h ∉ principalRow Q q)
    {x y z : 𝓞 K}
    (he : (bandStart P (z + h*x),bandStart Q (z + h*x)) =
      (bandStart P (z + h*y),bandStart Q (z + h*y))) : x-y ∈ bandPeriod P Q :=
  ⟨band_fibre hP hh (congrArg Prod.fst he),band_fibre hQ hk (congrArg Prod.snd he)⟩

end SarnakK.PrimeTransfer
