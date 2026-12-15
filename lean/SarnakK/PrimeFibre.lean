module

public import Mathlib

/-!
# Prime labels over one rational prime

The pruning argument discards pairs over the same rational prime.
The two prime ideals need not coincide. In a window with one generator
per ideal, there are at most [K : ℚ] choices for the second label.
This uses the fundamental identity, including ramified primes.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField BigOperators Classical

/-- Count all primes above a maximal ideal of the integers. -/
theorem primes_over_bound (K : Type) [Field K] [NumberField K]
    (I : Ideal ℤ) [I.IsMaximal] :
    Fintype.card (I.primesOver (𝓞 K)) ≤ Module.finrank ℚ K := by
  calc
    _ = ∑ _q : I.primesOver (𝓞 K), (1 : ℕ) := by simp
    _ ≤ ∑ q : I.primesOver (𝓞 K), q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ =>
        Nat.mul_pos (q.val.ramificationIdx_pos ℤ) (q.val.inertiaDeg_pos ℤ)
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 K)
    _ = _ := NumberField.RingOfIntegers.rank K

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem over_of_nat_mem {J : Ideal (𝓞 K)} (hJ : J.IsPrime)
    {r : ℕ} (hr : r.Prime) (hm : (r : 𝓞 K) ∈ J) :
    J.LiesOver (Ideal.span {(r : ℤ)}) := by
  let _ : Fact r.Prime := ⟨hr⟩
  refine ⟨(Int.ideal_span_isMaximal_of_prime r).eq_of_le
    (hJ.comap (algebraMap ℤ (𝓞 K))).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
  rw [Ideal.mem_comap, map_natCast]
  exact hm

/-- The label map may be any choice of rational prime lying below
the principal prime. Injectivity of the ideal map excludes associates. -/
theorem prime_fibre_bound (P : Finset (𝓞 K)) (l : 𝓞 K → ℕ)
    (hp : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    (hl : ∀ q ∈ P, Nat.Prime (l q))
    (hmem : ∀ q ∈ P, (l q : 𝓞 K) ∈ Ideal.span {q})
    {p : 𝓞 K} (h : p ∈ P) :
    (P.filter (fun q => l q = l p)).card ≤ Module.finrank ℚ K := by
  let _ : Fact (l p).Prime := ⟨hl p h⟩
  let I : Ideal ℤ := Ideal.span {(l p : ℤ)}
  let _ : I.IsMaximal := Int.ideal_span_isMaximal_of_prime (l p)
  let F := P.filter fun q => l q = l p
  have hP (q : ↥F) : q.val ∈ P := (Finset.mem_filter.mp q.property).1
  have hI (q : ↥F) : (Ideal.span {q.val}).LiesOver I := by
    apply over_of_nat_mem (Ideal.isPrime_of_prime (hp _ (hP q))) (hl p h)
    rw [← (Finset.mem_filter.mp q.property).2]
    exact hmem _ (hP q)
  let f : ↥F → I.primesOver (𝓞 K) := fun q =>
    ⟨Ideal.span {q.val}, Ideal.isPrime_of_prime (hp _ (hP q)), hI q⟩
  have hf : Function.Injective f := by
    intro q t he
    exact Subtype.ext (hinj (hP q) (hP t) (congrArg Subtype.val he))
  exact (Fintype.card_coe F).symm.trans_le
    ((Fintype.card_le_of_injective f hf).trans (primes_over_bound K I))

/-- The positive generator of the contraction of the principal ideal. -/
def rationalBelow (q : 𝓞 K) : ℕ :=
  Ideal.absNorm (Ideal.under ℤ (Ideal.span {q}))

theorem rationalBelow_spec {q : 𝓞 K} (hq : Prime (Ideal.span {q})) :
    Nat.Prime (rationalBelow q) ∧ (rationalBelow q : 𝓞 K) ∈ Ideal.span {q} := by
  let _ : (Ideal.span {q}).IsPrime := Ideal.isPrime_of_prime hq
  let _ : NeZero (Ideal.span {q}) := ⟨hq.ne_zero⟩
  exact ⟨Nat.absNorm_under_prime (Ideal.span {q}), Int.absNorm_under_mem (Ideal.span {q})⟩

theorem rational_fibre_bound (P : Finset (𝓞 K))
    (hp : ∀ q ∈ P, Prime (Ideal.span {q}))
    (hinj : Set.InjOn (fun q : 𝓞 K => Ideal.span ({q} : Set (𝓞 K))) ↑P)
    {p : 𝓞 K} (h : p ∈ P) :
    (P.filter (fun q => rationalBelow q = rationalBelow p)).card ≤ Module.finrank ℚ K :=
  prime_fibre_bound P rationalBelow hp hinj
    (fun q hq => (rationalBelow_spec (hp q hq)).1)
    (fun q hq => (rationalBelow_spec (hp q hq)).2) h

end SarnakK
