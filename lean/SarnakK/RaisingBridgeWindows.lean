module

public import SarnakK.RaisingBridgeFamily
public import SarnakK.RaisingBridgeDiagonal

/-!
# Windows of a wave dictionary

Shrink the window to the union of atom supports. Every nonzero site of
a prime pull then lands in the lower window, by the single-atom pull
condition. The budget controls the sup norm of every test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {U V : Set (𝓞 K → ℂ)} {a M : ℝ}

structure AtomWindow (U : Set Test) (M : ℝ) where
  sites : Finset (𝓞 K)
  active : ∀ x, x ∈ sites ↔ ∃ F ∈ U, F x ≠ 0
  mass : harmonicMoment sites (fun _ => 1) ≤ M ^ 2
  unit : ∀ F ∈ U, ∀ x, ‖F x‖ ≤ 1

theorem atomWindow_of_cover (S : Finset (𝓞 K))
    (h : ∀ F ∈ U, ∀ x ∉ S, F x = 0) (hm : harmonicMoment S (fun _ => 1) ≤ M ^ 2)
    (hu : ∀ F ∈ U, ∀ x, ‖F x‖ ≤ 1) : Nonempty (AtomWindow U M) := by
  let T := S.filter (fun x => ∃ F ∈ U, F x ≠ 0)
  refine ⟨⟨T,fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,?_⟩,?_,hu⟩⟩
  · rintro ⟨F,hF,hx⟩
    exact Finset.mem_filter.mpr ⟨Classical.byContradiction fun hn => hx (h F hF x hn),F,hF,hx⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))).trans hm

theorem AtomWindow.support (W : AtomWindow U M) {F : Test} (h : WaveCost U a F) :
    ∀ x ∉ W.sites, F x = 0 := by
  intro x hx
  exact h.vanishes fun X hX => Classical.byContradiction fun hz =>
    hx ((W.active x).mpr ⟨X,hX,hz⟩)

theorem AtomWindow.sup (W : AtomWindow U M) {F : Test} (h : WaveCost U a F) (x : 𝓞 K) :
    ‖F x‖ ≤ a := by
  induction h with
  | zero => simp
  | atom h => exact W.unit _ h x
  | scale r _ ih =>
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg r)
  | sub _ _ ih ij =>
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add ih ij)
  | increase h _ ih => exact ih.trans h

theorem AtomWindow.pull_sites (W : AtomWindow U M) (T : AtomWindow V M)
    {P : Finset (𝓞 K)} {c : ℝ}
    (hh : ∀ p ∈ P, ∀ A ∈ U, WaveCost V c (primePull p A)) :
    ∀ p ∈ P, ∀ x ∉ T.sites, p * x ∉ W.sites := by
  intro p hp x hx h
  obtain ⟨A,hA,hne⟩ := (W.active _).mp h
  have hz := T.support (hh p hp A hA) x hx
  exact hne (neg_eq_zero.mp hz)

theorem AtomWindow.average_support (W : AtomWindow U M)
    {P : Finset (𝓞 K)} {X : 𝓞 K → Test}
    (hX : ∀ p ∈ P, ∀ x ∉ W.sites, X p x = 0) :
    ∀ x ∉ W.sites, (∑ p ∈ P, primeWeight P p • X p) x = 0 := by
  intro x hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun p hp => by rw [Pi.smul_apply,hX p hp x hx,smul_zero]

end SarnakK.PrimeTransfer
