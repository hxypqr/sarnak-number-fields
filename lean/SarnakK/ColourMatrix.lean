module

public import SarnakK.LiftCRT
public import SarnakK.PrimeFibre

/-!
# Rational colours and the coefficient lattices

For a homogeneous substitution, the rational prime below p is a
multiple of p in the ring of integers. Taking determinants shows
that the determinant at p divides a power of this prime. This gives
the disjoint-colour assertions without computing the norm exponent
or diagonalizing the substitution. The level M is unrestricted.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Matrix
open scoped NumberField BigOperators

variable {K : Type} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two identities needed from substitution in homogeneous degree d. -/
structure ColourMatrix (A : 𝓞 K → Matrix ι ι ℤ) (d : ℕ) : Prop where
  mul : ∀ a b, A (a * b) = A a * A b
  nat : ∀ n : ℕ, A (n : 𝓞 K) = (n : ℤ) ^ d • (1 : Matrix ι ι ℤ)

namespace ColourMatrix

variable {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ} (hA : ColourMatrix A d)
include hA

theorem comm (a b : 𝓞 K) : A a * A b = A b * A a := by
  rw [← hA.mul, ← hA.mul, mul_comm a b]

theorem one : A 1 = 1 := by
  simpa using hA.nat 1

theorem det_prod {α : Type*} (s : Finset α) (p : α → 𝓞 K) :
    (A (∏ i ∈ s, p i)).det = ∏ i ∈ s, (A (p i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, hA.one, Matrix.det_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, hA.mul, Matrix.det_mul, ih]

variable [NumberField K] {p q : 𝓞 K}

theorem det_dvd (hp : Prime (Ideal.span {p})) :
    (A p).det ∣ (rationalBelow p : ℤ) ^ (d * Fintype.card ι) := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (rationalBelow_spec hp).2
  refine ⟨(A b).det, ?_⟩
  rw [← Matrix.det_mul, ← hA.mul, ← hb, hA.nat, Matrix.det_smul, Matrix.det_one,
    mul_one, pow_mul]

theorem det_ne (hp : Prime (Ideal.span {p})) : (A p).det ≠ 0 := by
  have hpos : 0 < (rationalBelow p : ℤ) := by exact_mod_cast (rationalBelow_spec hp).1.pos
  obtain ⟨b, hb⟩ := hA.det_dvd hp
  intro hz
  rw [hz, zero_mul] at hb
  exact (pow_ne_zero _ hpos.ne') hb

theorem det_coprime (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hc : rationalBelow p ≠ rationalBelow q) : IsCoprime (A p).det (A q).det := by
  have h := (Nat.coprime_primes (rationalBelow_spec hp).1 (rationalBelow_spec hq).1).mpr hc
  have hpow : IsCoprime ((rationalBelow p : ℤ) ^ (d * Fintype.card ι))
      ((rationalBelow q : ℤ) ^ (d * Fintype.card ι)) := h.isCoprime.pow
  obtain ⟨u, v, huv⟩ := hpow
  obtain ⟨b, hb⟩ := hA.det_dvd hp
  obtain ⟨c, hc'⟩ := hA.det_dvd hq
  rw [hb, hc'] at huv
  refine ⟨u * b, v * c, ?_⟩
  calc
    _ = u * ((A p).det * b) + v * ((A q).det * c) := by ring
    _ = 1 := huv

variable {α β : Type*} {s : Finset α} {t : Finset β} {r : α → 𝓞 K} {z : β → 𝓞 K}

theorem det_prod_ne (hr : ∀ i ∈ s, Prime (Ideal.span {r i})) :
    (A (∏ i ∈ s, r i)).det ≠ 0 := by
  rw [hA.det_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => hA.det_ne (hr i hi)

/-- Labels may repeat on the same side. Only cross-colour collisions matter. -/
theorem det_prod_coprime (hr : ∀ i ∈ s, Prime (Ideal.span {r i}))
    (hz : ∀ j ∈ t, Prime (Ideal.span {z j}))
    (hc : ∀ i ∈ s, ∀ j ∈ t, rationalBelow (r i) ≠ rationalBelow (z j)) :
    IsCoprime (A (∏ i ∈ s, r i)).det (A (∏ j ∈ t, z j)).det := by
  rw [hA.det_prod, hA.det_prod]
  refine IsCoprime.prod_left fun i hi => ?_
  exact IsCoprime.prod_right fun j hj => hA.det_coprime (hr i hi) (hz j hj) (hc i hi j hj)

variable {R : Type*} [CommRing R]

theorem intersection (f : ℤ →+* R) (M : 𝓞 K) (hp : Prime (Ideal.span {p}))
    (hq : Prime (Ideal.span {q})) (hc : rationalBelow p ≠ rationalBelow q) (x : ι → R) :
    ((∃ u : ι → ℤ, (A p).map f *ᵥ x = f ∘ (A M *ᵥ u)) ∧
      (∃ v : ι → ℤ, (A q).map f *ᵥ x = f ∘ (A M *ᵥ v))) ↔
      ∃ w : ι → ℤ, x = f ∘ (A M *ᵥ w) :=
  lift_lattice_intersection f (A M) (A p) (A q) (hA.det_ne hp) (hA.det_ne hq)
    (hA.det_coprime hp hq hc) (hA.comm p M) (hA.comm q M) x

theorem prod_intersection (f : ℤ →+* R) (M : 𝓞 K)
    (hr : ∀ i ∈ s, Prime (Ideal.span {r i}))
    (hz : ∀ j ∈ t, Prime (Ideal.span {z j}))
    (hc : ∀ i ∈ s, ∀ j ∈ t, rationalBelow (r i) ≠ rationalBelow (z j)) (x : ι → R) :
    ((∃ u : ι → ℤ, (A (∏ i ∈ s, r i)).map f *ᵥ x = f ∘ (A M *ᵥ u)) ∧
      (∃ v : ι → ℤ, (A (∏ j ∈ t, z j)).map f *ᵥ x = f ∘ (A M *ᵥ v))) ↔
      ∃ w : ι → ℤ, x = f ∘ (A M *ᵥ w) :=
  lift_lattice_intersection f (A M) _ _ (hA.det_prod_ne hr) (hA.det_prod_ne hz)
    (hA.det_prod_coprime hr hz hc) (hA.comm _ M) (hA.comm _ M) x

variable {κ : Type*}

/-- A single distinguished colour suffices for the entire family. -/
theorem crt_step (M : 𝓞 K) (b : κ → 𝓞 K) (D : κ → ι → ℤ) (a : κ)
    (ha : Prime (Ideal.span {b a})) (hp : Prime (Ideal.span {p}))
    (hc : rationalBelow (b a) ≠ rationalBelow p)
    (hd : ∀ i, ∃ w, D i = A M *ᵥ w)
    (hcompat : ∀ i, ∃ u, A (b a) *ᵥ D i - A (b i) *ᵥ D a = A (M * p) *ᵥ u) :
    ∃ τ : ι → ℤ, (∃ w, τ = A M *ᵥ w) ∧
      ∀ i, ∃ y, D i + A (b i) *ᵥ τ = A (M * p) *ᵥ y := by
  rw [hA.mul M p] at hcompat ⊢
  exact lift_crt_step (A M) (A p) (fun i => A (b i)) D a
    (hA.det_ne ha) (hA.det_ne hp) (hA.det_coprime ha hp hc)
    (hA.comm _ M) (hA.comm _ p) (hA.comm p M) (fun i => hA.comm _ (b i)) hd hcompat

/-- The new level and the distinguished substitution can both be products. -/
theorem prod_crt_step (M : 𝓞 K) (b : κ → 𝓞 K) (D : κ → ι → ℤ) (a : κ)
    (ha : b a = ∏ i ∈ s, r i) (hp : p = ∏ j ∈ t, z j)
    (hr : ∀ i ∈ s, Prime (Ideal.span {r i}))
    (hz : ∀ j ∈ t, Prime (Ideal.span {z j}))
    (hc : ∀ i ∈ s, ∀ j ∈ t, rationalBelow (r i) ≠ rationalBelow (z j))
    (hd : ∀ i, ∃ w, D i = A M *ᵥ w)
    (hcompat : ∀ i, ∃ u, A (b a) *ᵥ D i - A (b i) *ᵥ D a = A (M * p) *ᵥ u) :
    ∃ τ : ι → ℤ, (∃ w, τ = A M *ᵥ w) ∧
      ∀ i, ∃ y, D i + A (b i) *ᵥ τ = A (M * p) *ᵥ y := by
  have h₁ : (A (b a)).det ≠ 0 := by rw [ha]; exact hA.det_prod_ne hr
  have h₂ : (A p).det ≠ 0 := by rw [hp]; exact hA.det_prod_ne hz
  have h₃ : IsCoprime (A (b a)).det (A p).det := by
    rw [ha, hp]
    exact hA.det_prod_coprime hr hz hc
  rw [hA.mul M p] at hcompat ⊢
  exact lift_crt_step (A M) (A p) (fun i => A (b i)) D a h₁ h₂ h₃
    (hA.comm _ M) (hA.comm _ p) (hA.comm p M) (fun i => hA.comm _ (b i)) hd hcompat

/-- On the old lattice one can cancel the substitution by a label
of colour distinct from the new prime P. -/
theorem cancel_level (M : 𝓞 K) {a P : 𝓞 K}
    (ha : Prime (Ideal.span {a})) (hP : Prime (Ideal.span {P}))
    (hc : rationalBelow a ≠ rationalBelow P) (v : ι → ℤ)
    (hM : ∃ w, v = A M *ᵥ w) (hsub : ∃ u, A a *ᵥ v = A (M * P) *ᵥ u) :
    ∃ u, v = A (M * P) *ᵥ u := by
  obtain ⟨w, hw⟩ := hM
  have hnew : A P *ᵥ v = A (M * P) *ᵥ w := by
    rw [hw, mulVec_mulVec, hA.comm P M, hA.mul M P]
  exact (hA.intersection (RingHom.id ℤ) (M * P) ha hP hc v).mp ⟨hsub, ⟨w, hnew⟩⟩

/-- Transfer the two corrections along a reached edge. The two
endpoint congruences and the comparison through the transported
member suffice. Neither edge label has to be coprime to M or P. -/
theorem edge_level (M p q : 𝓞 K) {a P : 𝓞 K}
    (ha : Prime (Ideal.span {a})) (hP : Prime (Ideal.span {P}))
    (hc : rationalBelow a ≠ rationalBelow P) (D Dx Dy τx τy : ι → ℤ)
    (hD : ∃ w, D = A M *ᵥ w) (hx : ∃ w, τx = A M *ᵥ w) (hy : ∃ w, τy = A M *ᵥ w)
    (hcx : ∃ u, Dx + A a *ᵥ τx = A (M * P) *ᵥ u)
    (hcy : ∃ u, Dy + A a *ᵥ τy = A (M * P) *ᵥ u)
    (he : ∃ u, A a *ᵥ D - A q *ᵥ Dx + A p *ᵥ Dy = A (M * P) *ᵥ u) :
    ∃ w, D + A q *ᵥ τx - A p *ᵥ τy = A (M * P) *ᵥ w := by
  have swap (b c : 𝓞 K) (v : ι → ℤ) :
      A b *ᵥ (A c *ᵥ v) = A c *ᵥ (A b *ᵥ v) := by
    rw [mulVec_mulVec, hA.comm b c, ← mulVec_mulVec]
  refine hA.cancel_level M ha hP hc _ ?_ ?_
  · obtain ⟨w, hw⟩ := hD
    obtain ⟨x, h₁⟩ := hx
    obtain ⟨y, h₂⟩ := hy
    refine ⟨w + A q *ᵥ x - A p *ᵥ y, ?_⟩
    rw [hw, h₁, h₂, swap q M, swap p M, mulVec_sub, mulVec_add]
  · obtain ⟨e, he'⟩ := he
    obtain ⟨x, h₁⟩ := hcx
    obtain ⟨y, h₂⟩ := hcy
    refine ⟨e + A q *ᵥ x - A p *ᵥ y, ?_⟩
    calc
      _ = (A a *ᵥ D - A q *ᵥ Dx + A p *ᵥ Dy) +
          A q *ᵥ (Dx + A a *ᵥ τx) - A p *ᵥ (Dy + A a *ᵥ τy) := by
        rw [mulVec_sub, mulVec_add, swap a q, swap a p, mulVec_add, mulVec_add]
        abel
      _ = _ := by
        rw [he', h₁, h₂, swap q (M * P), swap p (M * P), mulVec_sub, mulVec_add]

end ColourMatrix
end SarnakK
