module

public import SarnakK.IntegralForms
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Rational colours and the intersection of pullback lattices

For a prime generator p above r, write r = p s in the integers of K.
Substitution by s after substitution by p is multiplication by r^d
on degree d forms. This gives a direct Bézout argument even at primes
dividing the old level. Lists retain the multiplicity of each label.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open scoped NumberField

variable {R : Type} [CommRing R] {d : ℕ} {M a b : R} {f : R → ℝ}

theorem scalar_pullback (hf : Homogeneous d f) {r : ℕ} (ha : a ∣ (r : R))
    (h : Level d M (fun x => f (a * x))) :
    Level d M (fun x => (r : ℝ) ^ d * f x) := by
  obtain ⟨s,hs⟩ := ha
  refine level_congr (level_substitute s h) ?_
  intro x
  try dsimp only
  rw [← mul_assoc, ← hs, hf r x]

theorem integer_bezout {r s : ℕ} (h : Nat.Coprime r s) (i : ℕ) :
    ∃ u v : ℤ, (u : ℝ) * (r : ℝ) ^ i + (v : ℝ) * (s : ℝ) ^ i = 1 := by
  obtain ⟨u,v,he⟩ := (h.pow i i).isCoprime
  refine ⟨u,v,?_⟩
  have he' := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at he'
  exact he'

theorem form_intersection (hf : Homogeneous d f) {r s : ℕ}
    (ha : a ∣ (r : R)) (hb : b ∣ (s : R)) (hc : Nat.Coprime r s) :
    (Level d M (fun x => f (a * x)) ∧ Level d M (fun x => f (b * x))) ↔ Level d M f := by
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨u,v,he⟩ := integer_bezout hc d
    refine level_congr (level_plus (level_scale u (scalar_pullback hf ha h₁))
      (level_scale v (scalar_pullback hf hb h₂))) ?_
    intro x
    try dsimp only
    rw [← mul_assoc, ← mul_assoc, ← add_mul, he, one_mul]
  · exact fun h => ⟨level_substitute a h,level_substitute b h⟩

variable {K : Type} [Field K] [NumberField K]

def belowProduct (P : List (𝓞 K)) : ℕ := (P.map rationalBelow).prod

theorem divides_below_product (P : List (𝓞 K)) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    P.prod ∣ (belowProduct P : 𝓞 K) := by
  induction P with
  | nil => simp [belowProduct]
  | cons p P ih =>
    have h₁ : p ∣ (rationalBelow p : 𝓞 K) :=
      Ideal.mem_span_singleton.mp (rationalBelow_spec (hp p (by simp))).2
    have h₂ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    simpa only [belowProduct, List.map_cons, List.prod_cons, Nat.cast_mul] using mul_dvd_mul h₁ h₂

theorem below_product_coprime (P Q : List (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hne : ∀ p ∈ P, ∀ q ∈ Q, rationalBelow p ≠ rationalBelow q) :
    Nat.Coprime (belowProduct P) (belowProduct Q) := by
  have hsingle (p : 𝓞 K) (h : Prime (Ideal.span {p})) (S : List (𝓞 K))
      (hs : ∀ q ∈ S, Prime (Ideal.span {q}))
      (hd : ∀ q ∈ S, rationalBelow p ≠ rationalBelow q) :
      Nat.Coprime (rationalBelow p) (belowProduct S) := by
    induction S with
    | nil => simp [belowProduct]
    | cons q S ih =>
      rw [show belowProduct (q :: S) = rationalBelow q * belowProduct S by simp [belowProduct],
        Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_primes (rationalBelow_spec h).1
        (rationalBelow_spec (hs q (by simp))).1).mpr (hd q (by simp)),
        ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
          (fun u hu => hd u (List.mem_cons_of_mem _ hu))⟩
  induction P with
  | nil => simp [belowProduct]
  | cons p P ih =>
    rw [show belowProduct (p :: P) = rationalBelow p * belowProduct P by simp [belowProduct],
      Nat.coprime_mul_iff_left]
    exact ⟨hsingle p (hp p (by simp)) Q hq (hne p (by simp)),
      ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
        (fun u hu => hne u (List.mem_cons_of_mem _ hu))⟩

theorem disjoint_intersection {g : 𝓞 K → ℝ} (hg : Homogeneous d g) (m : 𝓞 K)
    (P Q : List (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hne : ∀ p ∈ P, ∀ q ∈ Q, rationalBelow p ≠ rationalBelow q) :
    (Level d m (fun x => g (P.prod * x)) ∧ Level d m (fun x => g (Q.prod * x))) ↔
      Level d m g :=
  form_intersection hg (divides_below_product P hp) (divides_below_product Q hq)
    (below_product_coprime P Q hp hq hne)

end SarnakK.Forms
