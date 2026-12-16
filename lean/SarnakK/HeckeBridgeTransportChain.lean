module

public import SarnakK.HeckeBridgeTransportLayerList

/-!
# Iterating transport along a finite sequence of path subgroups
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
variable {G H D : Type} [Group G] [Group H]

variable [Fintype D] {R : D → Type} [∀ d, Fintype (R d)]
    {A : Type} [AddCommGroup A] {U V H' : Subgroup G}
    {ρ b : ℝ} {N : ℕ} {x : G}
    {L : ∀ d, R d → G →* G} {M : ∀ d, R d → A →+ A}

/-- Total cost up to, but not including, layer n. -/
def width (N : ℕ → ℕ) (n : ℕ) := ∏ j ∈ Finset.range n, N j
def spent (N : ℕ → ℕ) (b : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (width N j:ℝ) * b j

structure Chain {E : ℕ → Type} [∀ j, AddCommGroup (E j)] (L : ∀ d, R d → G →* G) (ρ : ℝ) (H' : Subgroup G)
    (U : ℕ → Subgroup G) (s t : ℕ → Sizes G) (N : ℕ → ℕ) (b : ℕ → ℝ)
    (n : ℕ) where
  one_smooth : (t 0).smooth 1
  one_rat : (t 0).rational 1
  layer : ∀ j, j < n → Layer (U j) (U (j+1)) (E j)
  last : ∀ j, j < n → H' ≤ U (j+1)
  newBound : ℕ → Sizes G
  p : ∀ j, Sizes (E j)
  q : ∀ j, Sizes (E j)
  M : ∀ j d, R d → E j →+ E j
  mapped : ∀ j hj, SectionBounds (layer j hj) L (M j) (s j) (newBound j) (s (j+1)) (p j) (q j)
  split : ∀ j hj, ∀ x ∈ U j,
    Nonempty (Splittings ρ (M j) ((layer j hj).proj x) (p j) (q j) (N j) (b j))
  nonneg : ∀ j, j < n → 0 ≤ b j
  left : ∀ j, j < n → ∀ x y, (t j).smooth x → (newBound j).smooth y → (t (j+1)).smooth (x*y)
  right : ∀ j, j < n → ∀ x y, (t j).rational x → (newBound j).rational y → (t (j+1)).rational (y*x)

abbrev Admits (U V : Subgroup G) (s : Sizes G) :=
  Decomposition U V s.smooth s.rational

variable {N' : ℕ → ℕ} {b' : ℕ → ℝ} {s t : ℕ → Sizes G} {F : ℕ → Subgroup G} {n : ℕ}

theorem Chain.table {E : ℕ → Type} [∀ j, AddCommGroup (E j)] (c : Chain (E := E) L ρ H' F s t N' b' n)
    (hρ : 0 ≤ ρ) (hx : x ∈ F 0) :
    ∀ j, j ≤ n → Nonempty (Table ρ L x (Admits (F 0) H' (s 0)) (Admits (F j) H' (s j))
      (Admits ⊤ (F j) (t j)) (width N' j) (spent N' b' j)) := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨⟨Unit,by simp [width],fun _ => ⟨1,1⟩,
      fun _ => ⟨trivial,trivial,c.one_smooth,c.one_rat,?_⟩, fun _ _ => False,?_,?_⟩⟩
    · simpa [Pair.modify] using hx
    · simp [density,spent]
    · intro d r _ p hp
      refine ⟨(),?_⟩
      cases p
      simpa [Pair.error,Pair.modify] using hp
  | succ j ih =>
    obtain ⟨a⟩ := ih (by omega)
    have step (i : a.I) := (c.split j hj _ (a.good i).inside).some.table
      (c.mapped j hj) (c.last j hj) (a.good i).inside
    rw [show width N' (j+1) = width N' j * N' j from Finset.prod_range_succ _ _,
      show spent N' b' (j+1) = spent N' b' j + width N' j * b' j from Finset.sum_range_succ _ _]
    refine ⟨a.compose step hρ (c.nonneg j hj) ?_⟩
    intro p q hp hq
    refine ⟨trivial,trivial,c.left j hj _ _ hp.small hq.small,c.right j hj _ _ hp.rat hq.rat,?_⟩
    rw [Pair.combine_modify]
    exact hq.inside

end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
