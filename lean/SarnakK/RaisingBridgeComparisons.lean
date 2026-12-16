module

public import SarnakK.RaisingBridgeProjection

/-!
# Restoration errors for the two single-label tests

The approximating test is read on the grid as the test word. Both
the average push and the pushed pullback have a common pointwise
bound on that grid. No condition on their harmonic energy is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    {H : ℝ} (W : RowWords V R L H) (D : 𝓞 K → ℂ)

variable {F G W D} [Nonempty V] {O : Type} (o : X → O)

theorem RowRealization.compare_first (h : RowRealization F G W D)
    (hu : F.u = uniformResidue R) {B : ℝ} (hH : H ≤ B)
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B)
    (b : 𝓞 K → ℂ) (hc : G.covers b) (hb : ∀ n, ‖b n‖ ≤ H) :
    |testCross (averagePush P D) b - s * F.frozen (F.combine (W.raw F)) (G.read b)| +
    |testCross (∑ p ∈ P, primeWeight P p • W.project F G o p) b -
      s * F.frozen (W.average F o) (G.read b)| ≤ 2 * (δ * s * B^2) := by
  have hb' (x : X) (v : V) := (hb (G.site x v)).trans hH
  have ha := G.restore_weighted F h.weights (fun p => primePush p D) b hc (h.raw_bound hB) hb'
  have hy := G.restore_weighted F h.weights (W.project F G o) b hc
    (B := B) (fun d x v => by
      rw [W.read_project]
      exact (W.mean_bound F o hu x d v).trans hH) hb'
  simp only [h.raw] at ha
  simp only [W.read_project F G o] at hy
  rw [two_mul]
  exact add_le_add ha hy

omit [∀ d, Fintype (L d)] in
theorem RowRealization.compare_mark (h : RowRealization F G W D)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) {B : ℝ} (hH : H ≤ B)
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B)
    (b : 𝓞 K → ℂ) (hc : G.covers b) (hb : ∀ n, ‖b n‖ ≤ H) :
    |testCross b (orderedMass P 1 * b) - s * F.frozen (F.combine (W.marked F (G.read b))) (G.read b)| +
    |testEnergy b - s * F.frozen (G.read b) (G.read b)| ≤ 2 * (δ * s * B^2) := by
  have hb' (x : X) (v : V) := (hb (G.site x v)).trans hH
  have ha := G.restore_weighted F h.weights (fun p => primePush p (primePull p b)) b hc
    (h.mark_bound hp hB b hb) hb'
  have hy := G.restore_uniform F.hp F.pSum b b hc hb' hb'
  simp only [h.marked hp,push_pull_mark hp] at ha
  rw [testCross_self] at hy
  rw [two_mul,testCross_comm]
  exact add_le_add ha hy

end SarnakK.PrimeTransfer
