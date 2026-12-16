module

public import SarnakK.SignBridgeGraphTerminal
public import SarnakK.SignBridgeBadLabels

/-!
# Deleting horizontal relations and retaining a single oriented comparison
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open SimLift Horizontal

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}
variable {Z R : Finset (𝓞 K)} {Q : ℕ} {F : ↥Z → 𝓞 K → ℂ}
    {E E' : Finset ((↥Z × ↥R) × (↥Z × ↥R))}

local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

set_option maxHeartbeats 1700000 in
theorem horizontal_terminal (e : Coordinates K) (ι : Type) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ {γ : Type}
      {Z R : Finset (𝓞 K)} {F : ↥Z → 𝓞 K → ℂ} {E : Arcs Z R}
      {H Q N r : ℕ} {L X B C θ b T : ℝ} {A : BallSupply K},
    Rich Z R E F H Q N L X B C θ → R ⊆ A.T Q →
    0 < θ → 0 < C → 0 ≤ b → (A₀*Q)^2 * radius r b ≤ T →
    ∀ {U : Finset ι} {D : Finset ℕ} {z : ↥Z → V} {f : ↥Z → ι → V → ℝ},
    (∀ x i, i ∈ U → ∀ d ∈ D, ¬ Relation r (f x i) (Metric.closedBall (z x) T) d b) →
    C * ((8*(U.card*D.card*dK) + 2*dK:ℕ):ℝ) ≤ θ * R.card →
    let clean (a : ↥Z × ↥R) := ∀ i ∈ U, ∀ d ∈ D,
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
  obtain ⟨A₀,h₀,h⟩ := bad_labels_card (ι := ι) e
  refine ⟨A₀,h₀,?_⟩
  intro γ Z R F E H Q N r L X B C θ b T A hg hR ht hC hb hfit U D z f hno hcost clean Y col hc δ
  let bad (x : ↥Z) := badLabels e r U (f x) (Metric.closedBall (z x) T) D b R
  have hbad (x : ↥Z) : (bad x).card ≤ U.card*D.card*dK :=
    h A hR hb (Set.Subset.rfl (s := Metric.closedBall (z x) T)) hfit (hno x)
  have good (a : ↥Z × ↥R) (ha : a.2.val ∉ bad a.1) : clean a := by
    intro i hi d hd he
    exact ha (Finset.mem_filter.mpr ⟨a.2.property,i,hi,d,hd,he⟩)
  have hp (p) (h : p ∈ R) := (A.bounds Q p (hR h)).1
  obtain ⟨t,hY,s,G,hG,hg',hw,he⟩ := hg.select hp ((A.inj Q).mono hR) ht hC hbad hcost Y col
    (fun a ha hn hl hr => hc a ha hn (good a.1 hl) (good a.2 hr))
  refine ⟨t,hY,s,G,hG,hg',hw,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he a ha
  exact ⟨h₁,good a.1 h₂,good a.2 h₃,h₄⟩

end SarnakK.PrimeTransfer.MarkGraph
