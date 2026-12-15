module

public import SarnakK.LiftRegion
public import SarnakK.PeelingProcess

/-!
# A common set of surviving vertices for the whole lift

Removing a vertex erases both of its incidences. The two classes can
overlap and their minimum degree can be much greater than the threshold
for the four surrounding layers. The loss estimate uses the total
external deletion mass up to the current round.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type}

def cutAway (T : V → V → ℝ) (R : Finset V) (x y : V) : ℝ :=
  if x ∈ R ∨ y ∈ R then 0 else T x y

theorem cutAway_nonneg (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (R : Finset V) :
    ∀ x y, 0 ≤ cutAway T R x y := by
  intro x y
  unfold cutAway
  split
  · exact le_rfl
  · exact hp x y

theorem cutAway_le (T : V → V → ℝ) (hp : ∀ x y, 0 ≤ T x y) (R : Finset V) :
    ∀ x y, cutAway T R x y ≤ T x y := by
  intro x y
  unfold cutAway
  split
  · exact hp x y
  · exact le_rfl

theorem cutAway_symm (T : V → V → ℝ) (hs : ∀ x y, T x y = T y x) (R : Finset V) :
    ∀ x y, cutAway T R x y = cutAway T R y x := by
  intro x y
  by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [cutAway, hx, hy, hs x y]

theorem survivor_mass {m : ℝ} (hm : 0 ≤ m) (U R : Finset V) :
    mass m U ≤ mass m (U \ R) + mass m R := by
  have hsub : U ⊆ (U \ R) ∪ R := by
    intro x hx
    by_cases hr : x ∈ R
    · exact Finset.mem_union.mpr (.inr hr)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hx,hr⟩))
  unfold mass
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hm
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem survivor_degree {m t t₀ : ℝ} {T T' : V → V → ℝ} {A R : Finset V}
    (hrows : halfRows m t T T' A R) (ht : t ≤ t₀) {U : Finset V} (hU : U ⊆ A)
    (W : Finset V) (hd : ∀ x ∈ U, t₀ ≤ m * ∑ y ∈ W, T x y) :
    ∀ x ∈ U \ R, t₀ / 2 ≤ m * ∑ y ∈ W \ R, cutAway T' R x y := by
  intro x hx
  obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hx
  have h := hrows x (Finset.mem_sdiff.mpr ⟨hU hu,hn⟩) W (ht.trans (hd x hu))
  have he : (∑ y ∈ W \ R, cutAway T' R x y) = ∑ y ∈ W \ R, T' x y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [cutAway, hn, (Finset.mem_sdiff.mp hy).2]
  rw [he]
  linarith only [h, hd x hu]

variable [Fintype V]

theorem surviving_region {m t₀ t e σ β : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (ht₀ : t ≤ t₀)
    (T T' : V → V → ℝ) (hs : ∀ x y, T x y = T y x)
    (hr : ∀ x, (m * ∑ y, T x y) ≤ 1)
    (hp : ∀ x y, 0 ≤ T' x y) (hle : ∀ x y, T' x y ≤ T x y)
    (hext : (m * ∑ x, m * ∑ y, (T x y - T' x y)) ≤ e)
    {U W : Finset V} {Z : ℕ → Finset V}
    (h : LiftRegion m σ t₀ t (3 / 4 * β) T U W Z)
    (R : Finset V) (hrows : halfRows m t T T' (Z 4) R)
    (hmass : t * mass m R ≤ 4 * e) (hsize : 4 * e ≤ t * (t₀ / 2))
    (hsmall : 16 * (e + 2 * (4 * e / t)) ≤ β) :
    LiftRegion m σ (t₀ / 2) (t / 2) (β / 2) (cutAway T' R)
      (U \ R) (W \ R) (fun i => Z i \ R) := by
  have hu : U ∪ W ⊆ Z 4 := by
    rw [← h.start]
    exact h.nested 0 4 (by decide)
  have hR := le_of_mul_le_mul_left (hmass.trans hsize) ht
  constructor
  · rw [h.start]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  · intro i j hij x hx
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨h.nested i j hij hy,hn⟩
  · linarith only [survivor_mass hm U R, hR, h.leftSize]
  · linarith only [survivor_mass hm W R, hR, h.rightSize]
  · exact survivor_degree hrows ht₀ (fun _ hx => hu (Finset.mem_union.mpr (.inl hx))) W h.left
  · exact survivor_degree hrows ht₀ (fun _ hx => hu (Finset.mem_union.mpr (.inr hx))) U h.right
  · intro i hi
    exact survivor_degree hrows le_rfl (h.nested (i+1) 4 hi) (Z i) (h.back i hi)
  · intro S hS S' hS' hb hb'
    have hfull := h.paths S (fun _ hx => (Finset.mem_sdiff.mp (hS hx)).1)
      S' (fun _ hx => (Finset.mem_sdiff.mp (hS' hx)).1) hb hb'
    refine pruned_path_floor hm ht T (cutAway T' R) (fun x y => T x y - T' x y)
      hs hr (cutAway_nonneg T' hp R) (fun x y => (cutAway_le T' hp R x y).trans (hle x y))
      (fun x y => sub_nonneg.mpr (hle x y)) hext R ?_ hmass hsmall S S' hfull
    intro x hx y hy
    simp [cutAway, hx, hy]

end SarnakK.RobustSet
