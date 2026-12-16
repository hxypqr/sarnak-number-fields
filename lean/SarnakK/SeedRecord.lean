module

public import SarnakK.SeedState
public import SarnakK.SeedDecode
public import SarnakK.SeedMark
public import SarnakK.SeedDelete

/-!
# Pointwise reduction to the common fit and the query penalties

The upper sample supplies the entire message and every queried bit.
The precise outer factor uses the original reciprocal mass and the
number of original sites. No inverse multiplicity is charged on a
discarded row.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory Sampling Seed Finset
open scoped NumberField Classical BigOperators

variable {K I E : Type} [Field K] [NumberField K] [Fintype I] [Fintype E]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    {n : ℕ} {J : Finset K}
local notation "Y" => TimedOrbit K

variable (A : SeedFamily K)

theorem SeedFamily.nz (d : ↥A.P) : d.val ≠ 0 := A.nonzero _ d.property

def SeedFamily.box (e : Coordinates K) (a : I → 𝓞 K) (v : E → 𝓞 K)
    (b : 𝓞 K → 𝓞 K) {g : SeedCode K n × (↥J → ℝ) → ℝ} (hg : ∀ z, |g z| ≤ 1)
    (c : SeedPayload A.q A.nz n) : InitialBox J A.q a v where
  P := A.P
  nz := A.nonzero
  b := b
  μ := A.mass
  mass_pos := A.pos
  low := A.low
  high := A.high
  low_pos := A.low_pos
  read := decodePayload e A.nz g c
  bound := decodePayload_bound e A.nz hg c

def SeedFamily.record (e : Coordinates K) (a : I → 𝓞 K) (v : E → 𝓞 K)
    (b : 𝓞 K → 𝓞 K) {g : SeedCode K n × (↥J → ℝ) → ℝ} (hg : ∀ z, |g z| ≤ 1)
    (c : SeedPayload A.q A.nz n) : Record J (castWindow v) :=
  ((A.box e a v b hg c).plan c.1).record

def SeedFamily.deletion (e : Coordinates K) (b : 𝓞 K → 𝓞 K)
    (u : 𝓞 K → ↥J → 𝓞 K) (d : ↥A.P) (y : Y) : ℝ :=
  penalty A.q A.P id b u A.low d.val (readIdeal e A.q A.ne y.2)

set_option maxHeartbeats 2500000 in
theorem SeedFamily.loss (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (a : I → 𝓞 K) (ha : Function.Injective a) (v : E → 𝓞 K)
    (b : 𝓞 K → 𝓞 K) (u : 𝓞 K → ↥J → 𝓞 K)
    (hu : ∀ d ∈ A.P, ∀ j : ↥J, (u d j : K) = (d : K)*j.val)
    (hv : ∀ i, ∀ d ∈ A.P, ∀ j : ↥J, ∃ k, v k = a i + u d j)
    {g : SeedCode K n × (↥J → ℝ) → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    ∀ᵐ y ∂μ, (A.record e a v b hg (seedPayload e A.ne A.nz n y)).loss
      (seedBit y) (fun i => prediction μ i y) ≤
      A.mass⁻¹ / Fintype.card I * ∑ i ∈ univ.image a, ∑ p : ↥A.P,
        (seedError e μ (A.nz p) (seedFunction g) (timedShift e i y) +
          A.deletion e b u p (timedShift e i y)) := by
  let _ : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hm := ae_all_iff.mpr (fun d : ↥A.P =>
    h.seed_shifted_mark A.ne (A.nz d) (A.resolves _ d.property))
  have hs := ae_all_iff.mpr (fun i : I => h.prediction_shift hΩ hb hR (a i) 0)
  filter_upwards [h.seedBit_eq hR,ae_all_iff.mpr (prediction_bound μ),hm,hs]
    with y hbit hy hmark hshift
  let t := seedPayload e A.ne A.nz n y
  let z := readIdeal e A.q A.ne y.2
  let D := A.box e a v b hg t
  let err (i d : 𝓞 K) := if hd : d ≠ 0 then
    seedError e μ hd (seedFunction g) (timedShift e i y) else 0
  have he (i d : 𝓞 K) (hd : d ≠ 0) :
      err i d = seedError e μ hd (seedFunction g) (timedShift e i y) := dite_eq_left hd
  refine (D.loss_bound ha z u hu hv (seedBit y) _ hy err ?_ ?_).trans_eq ?_
  · intro i d hd
    rw [he _ _ (A.nonzero _ hd)]
    exact seedError_nonneg _ _ _ _ _
  · intro i d hd
    obtain ⟨hd',hdiv⟩ := mem_filter.mp hd
    let p : ↥A.P := ⟨d,hd'⟩
    have hi := hshift i
    simp only [Function.comp_apply,zero_add] at hi
    change (prediction μ (a i : K) y - decodePayload e A.nz g t (a i : K) (p.val : K)
      (fun j => seedBit y ((a i : K) + (p.val : K)*j.val)))^2 ≤ err _ _
    rw [he _ _ (A.nz p),seedError,hmark p (a i) hdiv,one_mul,hi]
    unfold t
    rw [decodePayload_eq e A.ne A.nz g (a i) p y _ hbit]
    exact le_of_eq (by ring)
  · rw [sum_image ha.injOn]
    refine congrArg (fun x : ℝ => A.mass⁻¹ / Fintype.card I * x) ?_
    refine sum_congr rfl fun i _ => ?_
    change (∑ d ∈ A.P, (err (a i) d + penalty A.q A.P id b u A.low d
      (z + Ideal.Quotient.mk A.q (a i)))) = _
    rw [← sum_attach]
    refine sum_congr rfl fun p _ => ?_
    rw [he _ _ (A.nz p),SeedFamily.deletion]
    exact congrArg (fun w => _ + penalty A.q A.P id b u A.low p.val w)
      (readIdeal_shiftState e A.q A.ne (a i) y.2).symm

end SarnakK.OrdinaryLaw
