module

public import SarnakK.RaisingBridgeRealization

/-!
# Lattice tests given by auxiliary row means

On each residue row, take the conditional average of decoded words.
Write the result on its original block. The average of these tests
recovers the finite conditional average pointwise on every block.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    {H : ℝ} (W : RowWords V R L H) (D : 𝓞 K → ℂ)

variable {O : Type} (o : X → O)

def RowWords.project (p : 𝓞 K) : 𝓞 K → ℂ :=
  if h : p ∈ P then G.write (fun x => W.mean F o x ⟨p,h⟩) else 0

theorem RowWords.read_project (d : ↥P) (x : X) :
    G.read (W.project F G o d.val) x = W.mean F o x d := by
  rw [RowWords.project,dite_eq_left d.property,G.read_write]

theorem RowWords.project_covered (d : ↥P) : G.covers (W.project F G o d.val) := by
  rw [RowWords.project,dite_eq_left d.property]
  exact G.write_covered _

theorem RowWords.project_bound (hH : 0 ≤ H) (hu : F.u = uniformResidue R)
    (p : 𝓞 K) (hp : p ∈ P) (n : 𝓞 K) : ‖W.project F G o p n‖ ≤ H := by
  rw [RowWords.project,dite_eq_left hp]
  exact G.write_bound _ hH (fun x => W.mean_bound F o hu x _) n

theorem RowWords.project_supported {S : Finset (𝓞 K)} (h : ∀ x v, G.site x v ∈ S)
    (p : 𝓞 K) (hp : p ∈ P) (n : 𝓞 K) (hn : n ∉ S) : W.project F G o p n = 0 := by
  rw [RowWords.project,dite_eq_left hp]
  exact G.write_supported h _ n hn

theorem RowWords.read_average (hw : ∀ d, F.w d = primeWeight P d.val) :
    G.read (∑ p ∈ P, primeWeight P p • W.project F G o p) = W.average F o := by
  rw [G.weighted_read F hw]
  simp only [W.read_project F G o]
  rfl

variable {F G W D} [Nonempty V]

theorem RowRealization.compare_distinct (h : RowRealization F G W D)
    (hu : F.u = uniformResidue R) {B : ℝ} (hH : H ≤ B)
    (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B) :
    |distinctCross P (fun p => primePush p D) - s * F.frozenDistinct (W.raw F)| +
    |distinctCross P (W.project F G o) - s * F.frozenDistinct (W.mean F o)| ≤
      2 * (δ * s * B^2) := by
  have ha := G.restore_distinct F h.weights (fun p => primePush p D) h.cover (h.raw_bound hB)
  have hb := G.restore_distinct F h.weights (W.project F G o) (W.project_covered F G o)
    (B := B) (fun d x v => by
      rw [W.read_project]
      exact (W.mean_bound F o hu x d v).trans hH)
  simp only [h.raw] at ha
  simp only [W.read_project F G o] at hb
  rw [two_mul]
  exact add_le_add ha hb

end SarnakK.PrimeTransfer
