module

public import SarnakK.RecordRecovery
public import SarnakK.DigitInverse
public import SarnakK.MitsuiScale
public import SarnakK.KaiVolume

/-!
# Applying the three specialized inputs

The count, interval inverse theorem and volume estimates are arguments.
The structural data and estimates in OrdinaryRows belong to the
number-field construction. All marks here come from the very elements
used in the prime average.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology PrimeClasses
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def principalRow (T : Finset (𝓞 K)) (i : ↥T) : Ideal (𝓞 K) :=
  Ideal.span ({i.val} : Set (𝓞 K))

/-- Data before the input theorems are applied. H encloses the prime
window and the word box. The lower and upper norm bounds are separate
from any assertion about the number of prime elements. -/
structure RowFrame (e : Coordinates K) (k : ℕ) where
  T : ℕ → Finset (𝓞 K)
  [inh : ∀ n, Nonempty ↥(T n)]
  [qsingle : ∀ n i, Fintype (𝓞 K ⧸ principalRow (T n) i)]
  [qall : ∀ n, Fintype (𝓞 K ⧸ (⨅ i, principalRow (T n) i))]
  J : ℕ → Type
  [codes : ∀ n, Fintype (J n)]
  [oneCode : ∀ n, Nonempty (J n)]
  f : ∀ n, J n → 𝓞 K → ℝ
  P : ℕ → ℕ
  H : ℕ → ℕ
  r : ℕ → ℝ
  side : ℝ → ℕ
  offset : ℝ → 𝓞 K
  m : ℕ
  order : k ≤ m + 2
  large : Tendsto P atTop atTop
  diverges : Tendsto r atTop atTop
  grows : Tendsto side atTop atTop
  enclosure : ∃ cH : ℝ, 0 < cH ∧ ∀ᶠ n in atTop,
    P n ≤ H n ∧ (H n : ℝ) ≤ cH * P n ∧
    T n ⊆ translateWindow (fun R => cube e (side R + 1)) offset (r n) ∧
    ∀ y ∈ translateWindow (fun R => cube e (side R + 1)) offset (r n),
      ∀ i, (e y i).natAbs < H n
  prime : ∀ᶠ n in atTop, ∀ y ∈ T n, Prime (Ideal.span ({y} : Set (𝓞 K)))
  distinct : ∀ᶠ n in atTop,
    Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)
  lower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ y ∈ T n,
    (P n : ℝ) ^ Module.finrank ℚ K / B ≤ (Ideal.absNorm (Ideal.span ({y} : Set (𝓞 K))) : ℝ)
  upperNorm : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ i,
    (Ideal.absNorm (principalRow (T n) i) : ℝ) ≤ L * (P n : ℝ) ^ Module.finrank ℚ K
  entropy : Tendsto (fun n => Real.log (Fintype.card (J n)) / Fintype.card ↥(T n)) atTop (𝓝 0)
  bounded : ∀ᶠ n in atTop, ∀ j x, |f n j x| ≤ 1

/-- A deterministic realization of the sampled quantities on the common frame.
A mixture need only satisfy the test bounds after integration. -/
structure OrdinaryRows (e : Coordinates K) (k : ℕ) (W : ℕ → Set (ℤ → ℂ))
    extends RowFrame e k where
  pick : ∀ n, (𝓞 K ⧸ (⨅ i, principalRow (T n) i)) → J n
  F : ∀ n, (𝓞 K ⧸ (⨅ i, principalRow (T n) i)) → 𝓞 K → ℝ
  u : ℕ → 𝓞 K → ℂ
  amplitude : ∀ᶠ n in atTop, ∀ y ∈ T n, ‖u n y‖ ≤ 1
  fit : Tendsto (fun n => 𝔼 z, 𝔼 x ∈ cube e (P n), wordMark (principalRow (T n)) z x *
    (f n (pick n z) x + F n z x) ^ 2) atTop (𝓝 0)
  upper : ∀ c : ℕ, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
    ∀ ψ : ∀ n, J n → 𝓞 K → ℂ, (∀ᶠ n in atTop, ∀ j, ψ n j ∈ pulledTests e W c) →
      ∀ᶠ n in atTop, (𝔼 z, ‖𝔼 x ∈ cube e (P n),
        (wordMark (principalRow (T n)) z x : ℂ) *
          ((F n z x : ℂ) * ψ n (pick n z) x)‖) ≤ b n

namespace OrdinaryRows
variable {e : Coordinates K} {k : ℕ} {W : ℕ → Set (ℤ → ℂ)}

def window (D : OrdinaryRows e k W) :=
  translateWindow (fun R => cube e (D.side R + 1)) D.offset

def toRecord (D : OrdinaryRows e k W) (hcount : MitsuiLower D.T D.P atTop)
    (hi : IntervalInverse W (D.m + 2)) : PrimeRecord e k where
  T := D.T
  inh := D.inh
  p n := principalRow (D.T n)
  qsingle := D.qsingle
  qall := D.qall
  J := D.J
  codes := D.codes
  oneCode := D.oneCode
  f := D.f
  pick := D.pick
  F := D.F
  u := D.u
  P := D.P
  H := D.H
  d n := (Module.finrank ℚ K : ℝ) / 2 * Real.log (D.P n : ℝ)
  r := D.r
  side := D.side
  offset := D.offset
  m := D.m
  order := D.order
  large := D.large
  diverges := D.diverges
  grows := D.grows
  geometry := by
    obtain ⟨cH,hcH,hbox⟩ := D.enclosure
    obtain ⟨B,hB,hlow⟩ := D.lower
    obtain ⟨C,_,hscale⟩ := primeScale_of_mitsui (A := fun n => D.window (D.r n))
      (H := D.H) e hcount D.large hcH hB hbox D.prime hlow
    exact ⟨C,hscale⟩
  norms := by
    obtain ⟨L,hL,hup⟩ := D.upperNorm
    refine ⟨L,hL,?_⟩
    filter_upwards [D.prime,hup] with n hn hu
    exact fun i => ⟨(hn i.val i.property).ne_zero, hu i⟩
  coprime := by
    filter_upwards [D.prime,D.distinct] with n hn hd
    exact principal_primes_coprime (D.T n) hn hd
  many := hcount.many D.large
  entropy := D.entropy
  bounded := D.bounded
  amplitude := D.amplitude
  fit := D.fit
  tests c _ := pulledTests e W c
  detect := dictionary_detection_of_interval e (by omega) hi D.large D.f D.bounded
  upper := D.upper

theorem forms_of_volume (D : OrdinaryRows e k W) (hcount : MitsuiLower D.T D.P atTop)
    (hi : IntervalInverse W (D.m + 2)) (hvol : KaiVolumeInput K D.window k) :
    (D.toRecord hcount hi).Forms :=
  kaiTwoFormInput_of_average e D.grows D.offset k
    (kaiAverageInput_of_volume K D.window k hvol)

/-- Cancellation of the original marked product from the three
one-dimensional or counting inputs and the internal row data. -/
theorem cancellation {ι : Type} (s : Finset ι) (hs : 2 ≤ s.card)
    (j : ι) (hj : j ∈ s) (a : ι → 𝓞 K) (ha : a j = 0) (hinj : Set.InjOn a ↑s)
    (D : OrdinaryRows e s.card W) (hcount : MitsuiLower D.T D.P atTop)
    (hi : IntervalInverse W (D.m + 2)) (hvol : KaiVolumeInput K D.window s.card) :
    Tendsto ((D.toRecord hcount hi).marked s a) atTop (𝓝 0) :=
  PrimeRecord.cancellation s hs j hj a ha hinj _ (D.forms_of_volume hcount hi hvol)

end OrdinaryRows

/-- Keep the supplied interval inverse theorem distinct from the
arithmetic estimate for its pullbacks. -/
theorem both_of_interval_and_records {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ s : ℕ, 2 ≤ s → IntervalInverse W s)
    (hmax : Hecke.Hypothesis K → ∀ e : Coordinates K, MaximalTestDecay e (pulledTests e W))
    (hr : RecordRealization K) : Theorem12 K ∧ Theorem11 K :=
  both_of_even_recovery (fun hK e => shortBoxInput_of_interval e hi (hmax hK e))
    (even_of_records hr)

end SarnakK
