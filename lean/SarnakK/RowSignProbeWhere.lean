module

public import SarnakK.RowSignHeight

/-!
# Additional algebraic restrictions on the family of probes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField Filter PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open Hecke

variable {K : Type} [Field K] [NumberField K]

def QuantitativeProbeAt (e : Coordinates K) (Φ : Finset Letter → ℕ → Prop) (s : ℕ) : Prop :=
  ∀ z : ℕ → ℕ, TowerBound z → (∀ n, 0 < z n) →
    ∃ T : ℕ → Finset Letter, ∃ u U : ℕ → ℕ, ∃ τ : ℕ → ℝ,
    TowerBound u ∧ TowerBound U ∧ (∀ n, 0 < τ n) ∧ RealTowerBound (fun n => (τ n)⁻¹) ∧
    (∀ n, ∀ b ∈ T n, SmallLetter b (u n)) ∧
    (∀ n, ∃ w ≤ u n, Φ (T n) w) ∧
    ∀ n N, U n ≤ N → GlobalProbe e N s (latticeProbes e (T n) N) (z n : ℝ)⁻¹ (τ n)


def QuantitativeProbeWhere (e : Coordinates K) (Φ : Finset Letter → ℕ → Prop) : Prop :=
  ∀ s : ℕ, 2 ≤ s → QuantitativeProbeAt e Φ s

variable {e : Coordinates K} {Φ : Finset Letter → ℕ → Prop}

theorem QuantitativeProbeWhere.probe (h : QuantitativeProbeWhere e Φ) :
    QuantitativeProbe e := by
  intro s hs z hz hp
  obtain ⟨T,u,U,τ,hu,hU,hτ,hτ',hT,_,hd⟩ := h s hs z hz hp
  exact ⟨T,u,U,τ,hu,hU,hτ,hτ',hT,hd⟩

theorem QuantitativeProbe.where_true (h : QuantitativeProbe e) :
    QuantitativeProbeWhere e (fun _ _ => True) := by
  intro s hs z hz hp
  obtain ⟨T,u,U,τ,hu,hU,hτ,hτ',hT,hd⟩ := h s hs z hz hp
  exact ⟨T,u,U,τ,hu,hU,hτ,hτ',hT,fun n => ⟨u n,le_rfl,trivial⟩,hd⟩

theorem letter_data_conjugates {T : Finset Letter} {Ψ : Presentation → Prop}
    (h : ∀ b ∈ T, Ψ b.data) : ∀ b ∈ withConjugates T, Ψ b.data := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb|hb
  · exact h b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact h a ha

end SarnakK.Malcev
