module

public import SarnakK.RowSignProbe
public import SarnakK.HeckeBridgeRealBounds

/-!
# Quantitative control of the inverse probes on the unit coordinate box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField Filter PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators ComplexConjugate

open Hecke

/-- The variable polynomial trajectory has no height restriction. -/
structure SmallLetter (b : Letter) (u : ℕ) : Prop where
  dim : b.data.dim ≤ u
  degree : b.data.degree ≤ u
  lip : b.data.L ≤ u
  modulus : ∀ x y : Space b.data.dim, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖b.F x - b.F y‖ ≤ u * ‖x-y‖

/-- A uniform modulus before freezing the observable. -/
structure SmallPresentation (p : Presentation) (u : ℕ) : Prop where
  dim : p.dim ≤ u
  degree : p.degree ≤ u
  lip : p.L ≤ u
  modulus : ∀ x y : Space p.dim, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    p.L * ‖p.chart.displacement x y‖ ≤ u * ‖x-y‖

theorem SmallPresentation.letter {b : Letter} {u : ℕ} (h : SmallPresentation b.data u) :
    SmallLetter b u :=
  ⟨h.dim,h.degree,h.lip,fun x y hx hy => (b.obs.lip x y).trans (h.modulus x y hx hy)⟩

theorem SmallLetter.conjugate {b : Letter} {u : ℕ} (h : SmallLetter b u) :
    SmallLetter b.conjugate u := by
  refine ⟨h.dim,h.degree,h.lip,?_⟩
  intro x y hx hy
  change ‖conj (b.F x) - conj (b.F y)‖ ≤ _
  rw [← map_sub,Complex.norm_conj]
  exact h.modulus x y hx hy

theorem SmallLetter.mono {b : Letter} {u v : ℕ} (h : SmallLetter b u) (hu : u ≤ v) :
    SmallLetter b v := by
  have hr : (u : ℝ) ≤ v := by exact_mod_cast hu
  exact ⟨h.dim.trans hu,h.degree.trans hu,h.lip.trans hr,
    fun x y hx hy => (h.modulus x y hx hy).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))⟩

theorem SmallLetter.withConjugates {T : Finset Letter} {u : ℕ}
    (h : ∀ b ∈ T, SmallLetter b u) : ∀ b ∈ Malcev.withConjugates T, SmallLetter b u := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb|hb
  · exact h b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  exact (h a ha).conjugate

theorem Presentation.bounded (p : Presentation) : ∃ u, SmallPresentation p u := by
  obtain ⟨C,hC,d,hd⟩ := p.chart.displacement_modulus
  obtain ⟨n,hn⟩ := exists_nat_gt (max p.L (p.L*C))
  let u := max (max p.dim p.degree) n
  have hu : max p.L (p.L*C) ≤ u := hn.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨u,le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
    (le_max_left _ _).trans hu,?_⟩
  intro x y hx hy
  have he := hd (R := 1) le_rfl x y hx hy
  rw [one_pow,mul_one] at he
  exact (mul_le_mul_of_nonneg_left he p.nonneg).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hu) (norm_nonneg _))

theorem Letter.bounded (b : Letter) : ∃ u, SmallLetter b u := by
  obtain ⟨u,h⟩ := b.data.bounded
  exact ⟨u,h.letter⟩

variable {K : Type} [Field K] [NumberField K]

def QuantitativeProbe (e : Coordinates K) : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ z : ℕ → ℕ, TowerBound z → (∀ n, 0 < z n) →
    ∃ T : ℕ → Finset Letter, ∃ u U : ℕ → ℕ, ∃ τ : ℕ → ℝ,
    TowerBound u ∧ TowerBound U ∧ (∀ n, 0 < τ n) ∧ RealTowerBound (fun n => (τ n)⁻¹) ∧
    (∀ n, ∀ b ∈ T n, SmallLetter b (u n)) ∧
    ∀ n N, U n ≤ N → GlobalProbe e N s (latticeProbes e (T n) N) (z n : ℝ)⁻¹ (τ n)

end SarnakK.Malcev
