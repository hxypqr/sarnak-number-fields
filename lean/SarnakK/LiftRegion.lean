module

public import SarnakK.QuantitativeCore
public import SarnakK.BipartitePrune
public import SarnakK.ExpansionLayers

/-!
# The two vertex classes and the four expansion layers

These are the sets used before a simultaneous lift. All degree bounds
and path counts refer to the same subgraph on the last layer.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

def firstDegree (C d : ℝ) : ℝ := d * coreMass C d / 100
def seedFloor (C d σ : ℝ) : ℝ := pathFloor (coreMass C d) σ
def layerDegree (C d σ : ℝ) : ℝ := min (firstDegree C d) (seedFloor C d σ / 1000)

/-- The conditions for the spectral cutoff a. -/
structure CutoffBounds (C d ε a σ : ℝ) : Prop where
  Cpos : 0 < C
  dpos : 0 < d
  epos : 0 ≤ ε
  apos : 0 < a
  spos : 0 < σ
  degree : 2 * ε ≤ d
  trunc : 2 * ε ≤ a ^ 2
  absorb : 4 * C * ε ≤ a ^ 4
  density : 2 * a ^ 2 ≤ 1 / (2 * C) * d ^ 3
  paths : a ^ 2 ≤ coreMass C d ^ 2 * σ ^ 4 / 200

theorem degree_thresholds {C d σ : ℝ} (hc : 0 < C) (hd : 0 < d) (hσ : 0 < σ) :
    0 < firstDegree C d ∧ 3 * firstDegree C d ≤ d * coreMass C d ∧
    0 < layerDegree C d σ ∧ layerDegree C d σ ≤ firstDegree C d ∧
    16 * layerDegree C d σ ≤ seedFloor C d σ := by
  have hk := coreMass_pos hc hd
  have hb : 0 < seedFloor C d σ := pathFloor_pos hk hσ
  have ht : 0 < firstDegree C d := by unfold firstDegree; positivity
  refine ⟨ht, ?_, lt_min ht (by positivity), min_le_left _ _, ?_⟩
  · unfold firstDegree
    linarith only [mul_pos hd hk]
  · have h : layerDegree C d σ ≤ seedFloor C d σ / 1000 := min_le_right _ _
    linarith only [h, hb]

structure LiftRegion (m σ t₀ t β : ℝ) (T : V → V → ℝ)
    (U W : Finset V) (Z : ℕ → Finset V) : Prop where
  start : Z 0 = U ∪ W
  nested : ∀ i j, i ≤ j → Z i ⊆ Z j
  leftSize : t₀ ≤ mass m U
  rightSize : t₀ ≤ mass m W
  left : ∀ x ∈ U, t₀ ≤ m * ∑ y ∈ W, T x y
  right : ∀ x ∈ W, t₀ ≤ m * ∑ y ∈ U, T x y
  back : ∀ i < 4, ∀ x ∈ Z (i + 1), t ≤ m * ∑ y ∈ Z i, T x y
  paths : ∀ S ⊆ U, ∀ S' ⊆ U, σ ≤ mass m S → σ ≤ mass m S' →
    β ≤ m * ∑ x ∈ S, step m T (step m T (two m T S')) x

theorem region_of_core {m d t₀ t κ β σ : ℝ}
    (hm : 0 < m) (hcap : m * Fintype.card V ≤ 1)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hle : t ≤ t₀) (hsmall : 3 * t₀ ≤ d * κ) (hβ : 16 * t ≤ β)
    (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (A : Finset V) (hA : κ ≤ mass m A)
    (hpath : ∀ S ⊆ A, ∀ S' ⊆ A, σ ≤ mass m S → σ ≤ mass m S' →
      β ≤ m * ∑ x ∈ S, step m T (step m T (two m T S')) x) :
    ∃ U ⊆ A, ∃ W : Finset V, ∃ Z : ℕ → Finset V,
      LiftRegion m σ t₀ t (3 / 4 * β) (onSet T (Z 4)) U W Z := by
  obtain ⟨U,hU,W,hu,hw,hl,hrr⟩ :=
    bipartite_prune hm hcap hd (ht.trans hle) hsmall T hp hs hr h1 A hA
  let Z := layers m t T (U ∪ W)
  have hn (i j : ℕ) (h : i ≤ j) : Z i ⊆ Z j := layers_mono m t T (U ∪ W) h
  have hU4 : U ⊆ Z 4 := fun _ hx =>
    layers_start m t T (U ∪ W) 4 (Finset.mem_union.mpr (.inl hx))
  have hW4 : W ⊆ Z 4 := fun _ hx =>
    layers_start m t T (U ∪ W) 4 (Finset.mem_union.mpr (.inr hx))
  refine ⟨U,hU,W,Z,rfl,hn,hu,hw,?_,?_,?_,?_⟩
  · intro x hx
    rw [onSet_degree T (hU4 hx) hW4]
    exact hl x hx
  · intro x hx
    rw [onSet_degree T (hW4 hx) hU4]
    exact hrr x hx
  · intro i hi x hx
    rw [onSet_degree T (hn (i+1) 4 hi hx) (hn i 4 hi.le)]
    have hstart : ∀ u ∈ U ∪ W, t ≤ m * ∑ y ∈ U ∪ W, T u y := by
      intro u h
      have h0 := layers_bipartite hm.le hle T hp hs U W hl hrr 0 u h
      simp only [layers] at h0
      rw [onSet_degree T h (show U ∪ W ⊆ U ∪ W from fun _ hy => hy)] at h0
      exact h0
    exact layers_previous hm.le T hp hs (U ∪ W) hstart i x hx
  · intro S hS S' hS' hB hB'
    exact four_on_layers hm.le hcap ht hβ T hp hs h1 (U ∪ W) S S'
      (fun _ hx => Finset.mem_union.mpr (.inl (hS hx)))
      (hpath S (hS.trans hU) S' (hS'.trans hU) hB hB')

/-- The spectral comparison yields a single region before any deletions.
The choice of the first degree is independent of the test mass σ. -/
theorem lift_region {m C d ε a σ : ℝ}
    (hm : 0 < m) (hV : 0 < (Fintype.card V : ℝ)) (hcap : m * Fintype.card V ≤ 1)
    (h : CutoffBounds C d ε a σ)
    (T E : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, d ≤ m * ∑ y, T x y) (h1 : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hdom : ∀ x y, T x y ≤ C + E x y)
    (hE : ∀ f : V → ℝ, |m * ∑ x, f x * step m E f x| ≤ ε * (m * ∑ x, f x ^ 2)) :
    ∃ U W : Finset V, ∃ Z : ℕ → Finset V,
      LiftRegion m σ (firstDegree C d) (layerDegree C d σ)
        (3 / 4 * seedFloor C d σ) (onSet T (Z 4)) U W Z := by
  have hmass := degree_mass hm hV h.Cpos h.degree T E hr hdom hE
  obtain ⟨hsize,hden⟩ := core_density h.Cpos h.dpos hmass h.density
  have hk := coreMass_pos h.Cpos h.dpos
  obtain ⟨A,hA,hpath⟩ := paths_of_majorant hm hV hcap h.dpos.le hk h.spos hk.le
    h.Cpos.le h.epos h.apos h.trunc h.absorb T E hp hs hr h1 hdom hE hsize hden
  obtain ⟨_,ht₀,ht,hle,hβ⟩ := degree_thresholds h.Cpos h.dpos h.spos
  obtain ⟨U,_,W,Z,hZ⟩ := region_of_core hm hcap h.dpos.le ht.le hle ht₀ hβ T hp hs hr h1 A hA
    (fun S hS S' hS' hB hB' => (floor_le h.paths).trans (hpath S hS S' hS' hB hB'))
  exact ⟨U,W,Z,hZ⟩

end SarnakK.RobustSet
