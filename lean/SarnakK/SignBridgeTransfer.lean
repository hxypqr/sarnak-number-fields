module

public import SarnakK.SignBridgeDilation
public import SarnakK.SignBridgeMass
public import SarnakK.OrderedLevels

/-!
# Exact transfer at the weighted sign endpoint

An auxiliary prime distinct from the prime labels of the top mark
leaves it unchanged. The lowering identity for ordered prime lists
therefore gives both the single-band and crossed-band equalities
on the same ambient window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {Ω P Q T : Finset (𝓞 K)} {A : 𝓞 K → ℂ}

def Apart (P Q : Finset (𝓞 K)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}

omit [NumberField K] in
theorem Apart.symm (h : Apart P Q) : Apart Q P :=
  fun q hq p hp => (h p hp q hq).symm

def top (T : Finset (𝓞 K)) (n : 𝓞 K) : ℂ := markAt T n

theorem top_mul (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (ht : ∀ t ∈ T, Prime (Ideal.span {t})) (hd : Apart P T) :
    ∀ p ∈ P, ∀ n, top T (p*n) = top T n := by
  intro p h n
  unfold top markAt
  congr 1
  refine Finset.expect_congr rfl fun t _ => ?_
  have hh := Ideal.isPrime_of_prime (ht _ t.property)
  have he : p ∉ Ideal.span {t.val} := by
    intro hi
    exact hd p h _ t.property (((Ideal.isPrime_of_prime (hp p h)).isMaximal_of_ne_bot
      (hp p h).ne_zero).eq_of_le hh.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hi)).symm
  have iff : t.val ∣ p*n ↔ t.val ∣ n := by
    rw [← Ideal.mem_span_singleton,← Ideal.mem_span_singleton]
    exact ⟨fun hm => (hh.mem_or_mem hm).resolve_left he,
      fun hm => (Ideal.span {t.val}).mul_mem_left p hm⟩
  rw [iff]

theorem Fits.lower_inWindow (h : Fits Ω P A) : InWindow Ω (lower P A) := by
  constructor
  · intro n
    rw [lower_eq_weighted,Finset.sum_apply,Complex.im_sum]
    exact Finset.sum_eq_zero fun p hp => by simp [(h.pull hp).real]
  · simp [lower,h.zero]
  · intro n hn
    rw [lower_eq_weighted,Finset.sum_apply]
    exact Finset.sum_eq_zero fun p hp => by simp [(h.pull hp).outside n hn]

def pairing (Ω : Finset (𝓞 K)) (W A : Test) : ℂ :=
  PrimeTransfer.harmonic Ω (fun n => (weight .liouville n : ℂ)*W n) A

theorem pairing_mul (Ω : Finset (𝓞 K)) (W U A : Test) :
    pairing Ω W (U*A) = pairing Ω (W*U) A := by
  simp only [pairing,PrimeTransfer.harmonic,Pi.mul_apply,mul_assoc]

theorem pairing_eq {S : Finset (𝓞 K)} (W : Test)
    (hA : ∀ n ∉ Ω, A n = 0) (hS : ∀ n ∉ S, A n = 0) :
    pairing Ω W A = pairing S W A := by
  unfold pairing PrimeTransfer.harmonic
  refine (Finset.sum_subset (Finset.subset_union_left (s₁ := Ω) (s₂ := S)) ?_).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := Ω) (s₂ := S)) ?_).symm
  · intro n _ hn
    simp [hA _ hn]
  · intro n _ hn
    simp [hS _ hn]

theorem Fits.move (h : Fits Ω P A) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (W : Test) (hW : ∀ p ∈ P, ∀ n, W (p*n) = W n) :
    pairing Ω W (lower P A) = pairing Ω W (orderedMass P 1 * A) := by
  rw [pairing_eq W h.lower_inWindow.outside (lower_support P hp Ω A h.outside)]
  simpa only [pairing,PrimeTransfer.harmonic,PrimeTransfer.level,orderedMass,Pi.mul_apply,mul_one,mul_assoc]
    using (trlevels P hp W hW Ω A h.outside 0).symm

theorem Fits.swap (h : Fits Ω P A) (h' : Fits Ω Q A)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : Apart P Q) (W : Test)
    (hP : ∀ p ∈ P, ∀ n, W (p*n) = W n) (hQ : ∀ q ∈ Q, ∀ n, W (q*n) = W n) :
    pairing Ω W (orderedMass Q 1 * lower P A) =
      pairing Ω W (orderedMass P 1 * lower Q A) := by
  rw [pairing_mul,pairing_mul,h.move hp,h'.move hq,← pairing_mul,← pairing_mul,
    ← mul_assoc,← mul_assoc,mul_comm (orderedMass P 1)]
  · intro q hj n
    rw [Pi.mul_apply,Pi.mul_apply,hQ q hj,orderedMass_one_mul Q P hq hp hd.symm q hj]
  · intro p hi n
    rw [Pi.mul_apply,Pi.mul_apply,hP p hi,orderedMass_one_mul P Q hp hq hd p hi]

end SarnakK.WeightedDescent.Harmonic
