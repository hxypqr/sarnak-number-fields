module

public import SarnakK.KaiKBasis

/-!
# Zero entropy of the full action in the finite-open-cover formulation
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology Metric
open scoped Classical NumberField

variable {G X : Type} [AddCommGroup G] [MetricSpace X]
  {Q : ℕ → Finset G} {T : G → X → X}

/-- Each word selects one member of the open cover for each time in the
block. The corresponding intersections of inverse images form a subcover
of the joined cover with at most exp(d |Q|) members. -/
def OpenCoverZero (Q : ℕ → Finset G) (T : G → X → X) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : ι → Set X), (∀ j, IsOpen (U j)) →
    Set.univ ⊆ ⋃ j, U j →
    ∀ d : ℝ, 0 < d → ∀ᶠ H : ℕ in atTop,
      ∃ W : Finset (↥(Q H) → ι), (W.card : ℝ) ≤ Real.exp (d * (Q H).card) ∧
        ∀ x, ∃ w ∈ W, ∀ i, T i.val x ∈ U (w i)

omit [AddCommGroup G] in
theorem ZeroEntropy.openCover [CompactSpace X] (h : ZeroEntropy Q T) :
    OpenCoverZero Q T := by
  intro ι _ U hu ho d hd
  obtain ⟨δ,hδ,hle⟩ := lebesgue_number_lemma_of_metric isCompact_univ hu ho
  choose a ha using fun x => hle x (Set.mem_univ x)
  filter_upwards [h δ d hδ hd] with H hH
  obtain ⟨C,hC,hc⟩ := hH
  let code (x : X) (i : ↥(Q H)) := a (T i.val x)
  refine ⟨C.image code,(Nat.cast_le.mpr Finset.card_image_le).trans hC,?_⟩
  intro x
  obtain ⟨z,hz,hm⟩ := hc x
  exact ⟨code z,Finset.mem_image_of_mem _ hz,fun i =>
    ha _ (mem_ball.mpr (hm i.val i.property))⟩

omit [AddCommGroup G] in
theorem OpenCoverZero.spanning [CompactSpace X] (h : OpenCoverZero Q T) :
    ZeroEntropy Q T := by
  intro δ d hδ hd
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ball x (δ/2)) (fun _ => isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩)
  let U (s : ↥S) := ball s.val (δ/2)
  have hU : Set.univ ⊆ ⋃ s, U s := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hS hx)
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  filter_upwards [h _ U (fun _ => isOpen_ball) hU d hd] with H hH
  obtain ⟨W,hW,hw⟩ := hH
  let hit (w : ↥(Q H) → ↥S) (x : X) := ∀ i, T i.val x ∈ U (w i)
  let A := W.filter fun w => ∃ x, hit w x
  choose r hr using fun w : ↥A => (Finset.mem_filter.mp w.property).2
  have hA : A.card ≤ W.card := Finset.card_filter_le W _
  have hcard : (Finset.univ.image r).card ≤ A.card :=
    Finset.card_image_le.trans (by simp)
  refine ⟨_,(Nat.cast_le.mpr (hcard.trans hA)).trans hW,?_⟩
  intro x
  obtain ⟨w,hw',hx⟩ := hw x
  let u : ↥A := ⟨w,Finset.mem_filter.mpr ⟨hw',x,hx⟩⟩
  refine ⟨r u,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  intro i hi
  let j : ↥(Q H) := ⟨i,hi⟩
  have h₁ : dist (T i x) (w j).val < δ/2 := mem_ball.mp (hx j)
  have h₂ : dist (T i (r u)) (w j).val < δ/2 := mem_ball.mp (hr u j)
  exact (dist_triangle_right _ _ _).trans_lt (by linarith)

omit [AddCommGroup G] in
theorem openCoverZero_iff_spanning [CompactSpace X] :
    OpenCoverZero Q T ↔ ZeroEntropy Q T :=
  ⟨OpenCoverZero.spanning,ZeroEntropy.openCover⟩

end SarnakK
