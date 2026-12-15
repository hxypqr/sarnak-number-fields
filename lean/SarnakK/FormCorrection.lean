module

public import SarnakK.FormIntersection

/-!
# One correction for all local comparisons

The distinguished member is required to have a different colour from
the new prime. There is no restriction on the colours of the other
members. The same Bézout combination works in each homogeneous degree.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open scoped NumberField BigOperators

variable {R I : Type} [CommRing R] {d : ℕ} {M P : R}

theorem form_correction (a : I → R) (D : I → R → ℝ) (j : I) {r s : ℕ}
    (hr : a j ∣ (r : R)) (hs : P ∣ (s : R)) (hc : Nat.Coprime r s)
    (hd : ∀ i, Level d M (D i))
    (hcompat : ∀ i, Level d (M * P) (fun x => D i (a j * x) - D j (a i * x))) :
    ∃ τ : R → ℝ, Level d M τ ∧ ∀ i, Level d (M * P) (fun x => D i x + τ (a i * x)) := by
  obtain ⟨u,v,he⟩ := integer_bezout hc d
  obtain ⟨b,hb⟩ := hr
  refine ⟨_,level_scale (-u) (level_substitute b (hd j)),?_⟩
  intro i
  have hhom := homogeneous_of_integral (level_integral (hd i))
  have hP := scalar_pullback hhom hs (raise_level P (hd i))
  refine level_congr (level_plus (level_scale u (level_substitute b (hcompat i)))
    (level_scale v hP)) ?_
  intro x
  try dsimp only
  rw [← mul_assoc (a j) b x, ← hb, hhom r x, mul_left_comm (a i) b, Int.cast_neg]
  linear_combination D i x * he

theorem cancel_substitution {a : R} {r s : ℕ} (ha : a ∣ (r : R)) (hp : P ∣ (s : R))
    (hc : Nat.Coprime r s) {f : R → ℝ} (hf : Level d M f)
    (hx : Level d (M * P) (fun x => f (a * x))) :
    Level d (M * P) f :=
  (form_intersection (homogeneous_of_integral (level_integral hf)) ha hp hc).mp
    ⟨hx,raise_level P hf⟩

theorem corrected_edge {a p q : R} {r s : ℕ}
    (ha : a ∣ (r : R)) (hp : P ∣ (s : R)) (hc : Nat.Coprime r s)
    {D X Y τ υ : R → ℝ} (hd : Level d M D) (ht : Level d M τ) (hu : Level d M υ)
    (hx : Level d (M * P) (fun x => X x + τ (a * x)))
    (hy : Level d (M * P) (fun x => Y x + υ (a * x)))
    (he : Level d (M * P) (fun x => D (a * x) - X (q * x) + Y (p * x))) :
    Level d (M * P) (fun x => D x + τ (q * x) - υ (p * x)) := by
  refine cancel_substitution ha hp hc
    (level_sub (level_plus hd (level_substitute q ht)) (level_substitute p hu)) ?_
  refine level_congr (level_sub (level_plus he (level_substitute q hx)) (level_substitute p hy)) ?_
  intro x
  try dsimp only
  rw [mul_left_comm a q, mul_left_comm a p]
  ring

variable {K : Type} [Field K] [NumberField K]

/-- All homogeneous columns are corrected by one family. Summing its
positive-degree columns gives an integral polynomial vanishing at zero. -/
theorem simultaneous_correction {n : ℕ} (M P : 𝓞 K) (a : I → 𝓞 K)
    (D : I → Fin n → 𝓞 K → ℝ) (j : I)
    (ha : Prime (Ideal.span {a j})) (hp : Prime (Ideal.span {P}))
    (hne : rationalBelow (a j) ≠ rationalBelow P)
    (hd : ∀ i (k : Fin n), Level (k.val + 1) M (D i k))
    (hcompat : ∀ i (k : Fin n), Level (k.val + 1) (M * P)
      (fun x => D i k (a j * x) - D j k (a i * x))) :
    ∃ τ : Fin n → 𝓞 K → ℝ, (∀ k : Fin n, Level (k.val + 1) M (τ k)) ∧
      (∑ k, τ k 0) = 0 ∧ ∀ i (k : Fin n), Level (k.val + 1) (M * P)
        (fun x => D i k x + τ k (a i * x)) := by
  obtain ⟨hr,har⟩ := rationalBelow_spec ha
  obtain ⟨hs,hps⟩ := rationalBelow_spec hp
  have hc := (Nat.coprime_primes hr hs).mpr hne
  have h (k : Fin n) := form_correction a (fun i => D i k) j
    (Ideal.mem_span_singleton.mp har) (Ideal.mem_span_singleton.mp hps) hc
    (fun i => hd i k) (fun i => hcompat i k)
  choose τ hτ hcorr using h
  refine ⟨τ,hτ,?_,fun i k => hcorr k i⟩
  refine Finset.sum_eq_zero fun k _ => ?_
  have hx := homogeneous_of_integral (level_integral (hτ k)) 0 0
  simpa using hx

end SarnakK.Forms
