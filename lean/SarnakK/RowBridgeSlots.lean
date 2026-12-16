module

public import SarnakK.LawEntropyMarginal
public import SarnakK.MarkVariance
public import SarnakK.RowBridgeFreeze

/-!
# The selected cells, their complementary marks and their exact means
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.CellLaw
open scoped Classical BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    {Z : (Σ s, I s) → Type} [∀ l, Fintype (Z l)]
    (r : ∀ l, Z l) (d : ∀ s, I s)

def rowKeep : Finset (Σ s, I s) :=
  Finset.univ.filter fun l => l.2 = d l.1

def selectedMark (z : ∀ l, Z l) : ℝ :=
  ∏ s, hit (fun i => r ⟨s,i⟩) (d s) (z ⟨s,d s⟩)

def restMark (z : ∀ l, Z l) : ℝ :=
  ∏ s, U (fun i => r ⟨s,i⟩) (d s) (fun i => z ⟨s,i⟩)

def allMark (z : ∀ l, Z l) : ℝ :=
  𝔼 d, selectedMark r d z

omit [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)] in
theorem selectedMark_nonneg (z : ∀ l, Z l) : 0 ≤ selectedMark r d z :=
  Finset.prod_nonneg fun _ _ => by unfold hit; split <;> positivity

omit [∀ s, DecidableEq (I s)] in
theorem allMark_nonneg (z : ∀ l, Z l) : 0 ≤ allMark r z :=
  Finset.expect_nonneg fun _ _ => selectedMark_nonneg r _ z

theorem selectedMark_freeze (z u : ∀ l, Z l) :
    selectedMark r d (RecordFit.freeze (rowKeep d) z u) = selectedMark r d z := by
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [RecordFit.freeze_agree _ _ _ (show (⟨s,d s⟩ : Σ s, I s) ∈ rowKeep d by simp [rowKeep])]

omit [DecidableEq S] in
theorem restMark_congr (z u : ∀ l, Z l)
    (h : ∀ l, l ∉ rowKeep d → (z l = r l ↔ u l = r l)) :
    restMark r d z = restMark r d u := by
  refine Finset.prod_congr rfl fun s _ => U_congr _ _ _ _ fun i hi => ?_
  exact h ⟨s,i⟩ (by simpa [rowKeep] using hi)

omit [∀ s, DecidableEq (I s)] in
theorem allMark_congr (z u : ∀ l, Z l)
    (h : ∀ l, z l = r l ↔ u l = r l) :
    allMark r z = allMark r u := by
  refine Finset.expect_congr rfl fun d _ => Finset.prod_congr rfl fun s _ => ?_
  simp only [hit,h]

variable [∀ l, Nontrivial (Z l)] [∀ s, Nontrivial (I s)]

omit [∀ s, Nontrivial (I s)] [DecidableEq S] in
theorem restMark_nonneg (z : ∀ l, Z l) : 0 ≤ restMark r d z :=
  Finset.prod_nonneg fun _ _ => U_nonneg _ _ _

omit [∀ s, Nontrivial (I s)] in
theorem selectedMark_mean : (𝔼 z, selectedMark r d z) = 1 := by
  let F (s : S) (x : ∀ i : I s, Z ⟨s,i⟩) := hit (fun i => r ⟨s,i⟩) (d s) (x (d s))
  refine Eq.trans (Fintype.expect_equiv (slotEquiv Z) _ (fun z => ∏ s, F s (z s)) fun _ => rfl) ?_
  rw [expect_prod_coords F]
  refine Finset.prod_eq_one fun s _ => ?_
  exact RecordFit.hit_mean (fun i => r ⟨s,i⟩) (d s)

theorem restMark_mean : (𝔼 z, restMark r d z) = 1 := by
  let F (s : S) (x : ∀ i : I s, Z ⟨s,i⟩) := U (fun i => r ⟨s,i⟩) (d s) x
  refine Eq.trans (Fintype.expect_equiv (slotEquiv Z) _ (fun z => ∏ s, F s (z s)) fun _ => rfl) ?_
  rw [expect_prod_coords F]
  exact Finset.prod_eq_one fun s _ => U_mean _ _

theorem allMark_mean : (𝔼 z, allMark r z) = 1 := by
  unfold allMark
  rw [Finset.expect_comm]
  simp only [selectedMark_mean,Fintype.expect_const]

end SarnakK.CellLaw
