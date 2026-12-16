module

public import SarnakK.RaisingBridgeTables

/-!
# A lattice realization of the finite row model

Congruence, the sparse value of the rounded input, and coverage of
its pushed support now follow from the two grids. Only the geometric
inclusion of the pushed sites and the diameter of row displacements
are required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] (e : Coordinates K)
    {h : ℕ} (hh : 0 < h) {T X V : Type}
    {P : Finset (𝓞 K)} {M H : ℝ}

variable [Fintype X] [Fintype V] [∀ d, Fintype (PrimeAlphabet P d)]
    {J : Finset (𝓞 K)} (b : ↥J → T) (z₀ : 𝓞 K) (y : X → 𝓞 K) (z : V → 𝓞 K)
    (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (h₁ : ∑ x, μ x = 1)
    (hne : P.Nonempty) (hP : ∀ p ∈ P, Prime (Ideal.span {p}))
    {p : ↥J → ℝ} {s₀ δ₀ s δ : ℝ} (G₀ : HarmonicGrid K ↥(cube e h) p s₀ δ₀)
    (G : HarmonicGrid K V μ s δ)

omit [Fintype X] in
theorem HarmonicGrid.covers_push (d : 𝓞 K) (hd : d ≠ 0)
    (hc : ∀ j u, ∃ x v, G.site x v = d * G₀.site j u)
    {a : 𝓞 K → ℂ} (ha : G₀.covers a) : G.covers (primePush d a) := by
  intro n hn
  by_cases h : d ∣ n
  · obtain ⟨t,rfl⟩ := h
    rw [primePush_mul hd] at hn
    have ht : a t ≠ 0 := fun h => hn (by rw [h,smul_zero,neg_zero])
    obtain ⟨j,u,rfl⟩ := ha t ht
    exact hc j u
  exact (hn (by rw [primePush,ite_eq_right h])).elim

set_option maxHeartbeats 700000 in
theorem table_realization (f : T → ↥(cube e h) → ℂ)
    (hH : 0 ≤ H) (hf : ∀ j u, ‖f j u‖ ≤ H) (hM : 0 ≤ M)
    (hs₀ : ∀ j u, G₀.site j u = z₀ + h • j.val + u.val)
    (hs : ∀ x v, G.site x v = y x + z v)
    (hdisp : ∀ d : ↥P, ∀ v w, d.val ∣ z v - z w →
      quotient d.val (z v - z w) ∈ centredBox e (M*h))
    (hc : ∀ d : ↥P, ∀ j u, ∃ x v, G.site x v = d.val * G₀.site j u) :
    RowRealization (tableLabels e hh b z₀ y z μ hμ h₁ hne hP M) G
      (tableWords e hh P M z f hH hf) (G₀.write (fun j => f (b j))) := by
  refine ⟨fun _ => rfl,?_,?_,?_,?_⟩
  · intro d
    exact congrArg (Nat.cast : ℕ → ℝ) (ideal_quotient_card (Ideal.span {d.val}))
  · intro x d v
    rw [hs]
    exact latticeClass_iff _ _ _
  · intro x d v hd
    rw [hs] at hd ⊢
    let r := latticeClass d.val (-y x)
    let t := rowDisplacement z d.val r v
    have ht : t ∈ centredBox e (M*h) :=
      rowDisplacement_bound z d.val r _ (hdisp d) ((latticeClass_iff _ _ _).mpr hd)
    have he := G₀.decode_at e hh z₀ hs₀ b f (rowCenter z₀ y z x d) t hM ht
    rw [rowCenter,add_sub_cancel,← row_quotient z (prime_sign (hP d.val d.property)).1 (y x) hd] at he
    exact he
  intro d
  exact HarmonicGrid.covers_push e μ G₀ G d.val (prime_sign (hP d.val d.property)).1 (hc d)
    (G₀.write_covered _)

end SarnakK.PrimeTransfer
