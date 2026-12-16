module

public import SarnakK.SignBridgeGraphHorizontal

/-!
# A primary interpolation constant independent of the finite horizontal dictionary
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open SimLift Horizontal
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
set_option maxHeartbeats 1700000 in
theorem finite_terminal (e : Coordinates K) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ {ι γ : Type} [Fintype ι]
      {Z R : Finset (𝓞 K)} {F : ↥Z → 𝓞 K → ℂ} {E : Arcs Z R}
      {H Q N r : ℕ} {L X B C θ b T : ℝ} {A : BallSupply K},
    Rich Z R E F H Q N L X B C θ → R ⊆ A.T Q →
    0 < θ → 0 < C → 0 ≤ b → (A₀*Q)^2 * radius r b ≤ T →
    ∀ {D : Finset ℕ} {z : ↥Z → V} {f : ↥Z → ι → V → ℝ},
    (∀ x i, ∀ d ∈ D, ¬ Relation r (f x i) (Metric.closedBall (z x) T) d b) →
    C * ((8*(Fintype.card ι*D.card*dK) + 2*dK:ℕ):ℝ) ≤ θ * R.card →
    let clean (a : ↥Z × ↥R) := ∀ i, ∀ d ∈ D,
      ¬ Marked e r (f a.1 i) (Metric.closedBall (z a.1) T) d b a.2.val
    ∀ (Y : Finset γ) (colour : (↥Z × ↥R) × (↥Z × ↥R) → γ),
    (∀ a ∈ E, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val →
      clean a.1 → clean a.2 → colour a ∈ Y) →
    let δ := θ/2/((8*Y.card:ℕ):ℝ)
    ∃ t ∈ Y, ∃ side : ↥Z → Bool, ∃ G ⊆ E,
      Rich Z R G F H Q N L X B C δ ∧
      (∃ W : Finset (𝓞 K), Network (I := Z) (P := R) G W (δ/C)) ∧
      ∀ a ∈ G, rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val ∧
        clean a.1 ∧ clean a.2 ∧
        ((side a.1.1 = true ∧ side a.2.1 = false ∧ colour a = t) ∨
         (side a.2.1 = true ∧ side a.1.1 = false ∧ colour a.swap = t)) := by

  obtain ⟨A₀,h₀,h⟩ := horizontal_terminal e ℕ
  refine ⟨A₀,h₀,?_⟩
  intro ι γ inst Z R F E H Q N r L X B C θ b T A hg hR ht hC hb hfit D z f hno hcost clean Y col hc δ
  let s := Fintype.equivFin ι
  let U := Finset.range (Fintype.card ι)
  let g (x : ↥Z) (j : ℕ) : V → ℝ :=
    if hj : j < Fintype.card ι then f x (s.symm ⟨j,hj⟩) else 0
  have he (x) (i : ι) : g x (s i).val = f x i := by
    simp only [g,dite_eq_left (s i).isLt,Fin.eta,Equiv.symm_apply_apply]
  have hn (x : ↥Z) (j : ℕ) (hj : j ∈ U) (d : ℕ) (hd : d ∈ D) :
      ¬Relation r (g x j) (Metric.closedBall (z x) T) d b := by
    rw [show g x j = f x (s.symm ⟨j,Finset.mem_range.mp hj⟩) from
      dite_eq_left (Finset.mem_range.mp hj)]
    exact hno _ _ _ hd
  let clear (a : ↥Z × ↥R) := ∀ j ∈ U, ∀ d ∈ D,
    ¬ Marked e r (g a.1 j) (Metric.closedBall (z a.1) T) d b a.2.val
  have hall (a) (ha : clear a) : clean a := by
    intro i d hd
    rw [← he]
    exact ha _ (Finset.mem_range.mpr (s i).isLt) _ hd
  have hh := h hg hR ht hC hb hfit hn (by simpa only [U,Finset.card_range] using hcost)
    Y col (fun a ha hn h₁ h₂ => hc _ ha hn (hall _ h₁) (hall _ h₂))
  obtain ⟨t,hY,side,G,hG,hg',hW,hg''⟩ := hh
  refine ⟨t,hY,side,G,hG,hg',hW,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hg'' a ha
  exact ⟨h₁,hall _ h₂,hall _ h₃,h₄⟩

end SarnakK.PrimeTransfer.MarkGraph
