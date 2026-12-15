module

public import SarnakK.ColumnMultiplicity
public import SarnakK.ClosedMatrix

/-!
# From the minimum labelled degree to an arithmetic relation

The numerator and denominator are retained as lists of exactly twice
the walk length. The two sides can therefore be bounded using the same
short-product estimates as the accumulated error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.ColourMatrix
open Matrix SarnakK.Overlap
open scoped NumberField

variable {K V ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

theorem closed_relation {A : 𝓞 K → Matrix ι ι ℤ} {d : ℕ} (hA : ColourMatrix A d)
    {M : 𝓞 K} {P : Finset (𝓞 K)} (S : Finset V)
    (row : V → Finset (𝓞 K × 𝓞 K)) (go : V → (𝓞 K × 𝓞 K) → V)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hinj : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hrow : ∀ x ∈ S, ∀ e ∈ row x, e.1 ∈ P ∧ e.2 ∈ P ∧
      rationalBelow e.1 ≠ rationalBelow e.2 ∧ go x e ∈ S)
    {ℓ : ℕ} {b H : ℝ} (hb : 0 ≤ b)
    (hmin : ∀ x ∈ S, b + 2 * (ℓ : ℝ) * Module.finrank ℚ K * P.card ≤ ((row x).card : ℝ))
    (hbig : (S.card : ℝ) * ((((ℓ * Module.finrank ℚ K) ^ 2) ^ ℓ : ℕ) : ℝ) < b ^ ℓ)
    (f : ℤ →+* ℝ) (a : V → ι → ℝ) (err : V → 𝓞 K × 𝓞 K → ι → ℝ)
    (hedge : ∀ x, ∀ e ∈ row x, AtError A f M
      (act A f e.1 (a x) - act A f e.2 (a (go x e))) (err x e))
    (hB : ∀ t : List (𝓞 K), t.length < ℓ + ℓ → (∀ p ∈ t, p ∈ P) →
      ∀ y, ∀ e ∈ row y, ‖act A f t.prod (err y e)‖ ≤ H)
    (x : V) (hx : x ∈ S) :
    ∃ R T : List (𝓞 K), R.length = ℓ + ℓ ∧ T.length = ℓ + ℓ ∧
      (∀ p ∈ R, p ∈ P) ∧ (∀ p ∈ T, p ∈ P) ∧
      Ideal.absNorm (Ideal.span {R.prod}) ≠ Ideal.absNorm (Ideal.span {T.prod}) ∧
      ∃ z : ι → ℤ, ∃ w : ι → ℝ,
        (A R.prod - A T.prod).map f *ᵥ a x = f ∘ (A M *ᵥ z) + w ∧
          ‖w‖ ≤ ((ℓ + ℓ : ℕ) : ℝ) * H := by
  obtain ⟨u,v,hu,hv,hs,ht,hu',hv',_,hend,hne⟩ :=
    unequal_closed_walk S row go hp hinj hrow hb hmin hbig x hx
  have hm {r s : List (𝓞 K × 𝓞 K)} (hr : columnSafe P r) (hs' : columnSafe P s) :
      ∀ p ∈ r.map Prod.fst ++ s.map Prod.snd, p ∈ P := by
    intro p h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (hr.1 e he).1
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact (hs'.1 e he).2
  refine ⟨u.map Prod.fst ++ v.map Prod.snd, v.map Prod.fst ++ u.map Prod.snd,
    by simp [hu,hv], by simp [hu,hv], hm hs ht, hm ht hs, ?_, ?_⟩
  · simpa only [List.prod_append] using hne
  · have h := closed_telescope_bound hA row go err a hedge x u v hu' hv' hend hs.1 ht.1
      (H := H) (by rw [hu,hv]; exact hB)
    simpa only [List.prod_append, hu, hv] using h

end SarnakK.ColourMatrix
