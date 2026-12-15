module

public import SarnakK.LabelMultiplicity

/-!
# Comparison of a labelled bundle with a double sum

In the ordered edge ((x,q),(y,p)), the label p multiplies x and q
multiplies y. For fixed endpoints each pair (p,q) occurs at most
once. A nonnegative weight on a larger label set can therefore be
summed without the edge condition.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical BigOperators

variable {V J B : Type} {A : Finset V}

theorem edge_double_sum_on (E : Finset ((↥A × J) × (↥A × J))) (x y : ↥A)
    (L : Finset B) (ι : J → B) (hi : Function.Injective ι) (hm : ∀ j, ι j ∈ L)
    (F : B → B → ℝ) {c : ℝ} (hp : ∀ p ∈ L, ∀ q ∈ L, 0 ≤ F p q)
    (he : ∀ p q, ((x,q),(y,p)) ∈ E → c ≤ F (ι p) (ι q)) :
    c * (edgeCount E (fun a => a.1.val) x.val y.val : ℝ) ≤
      ∑ p ∈ L, ∑ q ∈ L, F p q := by
  let Z := bundle E (fun a => a.1.val) x.val y.val
  let π (e : (↥A × J) × (↥A × J)) := (ι e.2.2, ι e.1.2)
  have hinj : Set.InjOn π ↑Z := by
    intro e h e' h' heq
    obtain ⟨_, hx, hy⟩ := Finset.mem_filter.mp h
    obtain ⟨_, hx', hy'⟩ := Finset.mem_filter.mp h'
    exact Prod.ext (Prod.ext (Subtype.ext (hx.trans hx'.symm)) (hi (congrArg Prod.snd heq)))
      (Prod.ext (Subtype.ext (hy.trans hy'.symm)) (hi (congrArg Prod.fst heq)))
  have hsub : Z.image π ⊆ L ×ˢ L := by
    intro z hz
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨hm _, hm _⟩
  calc
    _ = ∑ _e ∈ Z, c := by
      change c * (Z.card : ℝ) = _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ Z, F (π e).1 (π e).2 := by
      refine Finset.sum_le_sum ?_
      rintro ⟨⟨x',q⟩,⟨y',p⟩⟩ h
      obtain ⟨hE, hx, hy⟩ := Finset.mem_filter.mp h
      have ex : x' = x := Subtype.ext hx
      have ey : y' = y := Subtype.ext hy
      subst x'
      subst y'
      exact he p q hE
    _ = ∑ z ∈ Z.image π, F z.1 z.2 :=
      (Finset.sum_image (f := fun z : B × B => F z.1 z.2) hinj).symm
    _ ≤ ∑ z ∈ L ×ˢ L, F z.1 z.2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro z hz _
      exact hp _ (Finset.mem_product.mp hz).1 _ (Finset.mem_product.mp hz).2
    _ = _ := by rw [Finset.sum_product]

theorem edge_double_sum_injective [Fintype B]
    (E : Finset ((↥A × J) × (↥A × J))) (x y : ↥A)
    (ι : J → B) (hi : Function.Injective ι)
    (F : B → B → ℝ) {c : ℝ} (hp : ∀ p q, 0 ≤ F p q)
    (he : ∀ p q, ((x,q),(y,p)) ∈ E → c ≤ F (ι p) (ι q)) :
    c * (edgeCount E (fun a => a.1.val) x.val y.val : ℝ) ≤ ∑ p, ∑ q, F p q :=
  edge_double_sum_on E x y Finset.univ ι hi
    (fun _ => Finset.mem_univ _) F (fun p _ q _ => hp p q) he

theorem edge_double_sum [Fintype J]
    (E : Finset ((↥A × J) × (↥A × J))) (x y : ↥A)
    (F : J → J → ℝ) {c : ℝ} (hp : ∀ p q, 0 ≤ F p q)
    (he : ∀ p q, ((x,q),(y,p)) ∈ E → c ≤ F p q) :
    c * (edgeCount E (fun a => a.1.val) x.val y.val : ℝ) ≤ ∑ p, ∑ q, F p q :=
  edge_double_sum_injective E x y id (fun _ _ h => h) F hp he

/-- Smooth majorants can have support larger than the original prime box. -/
theorem edge_double_sum_subset {P L : Finset J}
    (E : Finset ((↥A × ↥P) × (↥A × ↥P))) (x y : ↥A) (hPL : P ⊆ L)
    (F : J → J → ℝ) {c : ℝ} (hp : ∀ p ∈ L, ∀ q ∈ L, 0 ≤ F p q)
    (he : ∀ p q : ↥P, ((x,q),(y,p)) ∈ E → c ≤ F p.val q.val) :
    c * (edgeCount E (fun a => a.1.val) x.val y.val : ℝ) ≤
      ∑ p ∈ L, ∑ q ∈ L, F p q :=
  edge_double_sum_on E x y L Subtype.val Subtype.val_injective
    (fun j => hPL j.property) F hp he

end SarnakK.Overlap
