module

public import SarnakK.LawEntropyChoice
public import SarnakK.LawEntropySuccessor

/-!
# One complete random stage of the construction

All fresh cells and their geometry are specified before choosing the
current tuple. The input is a single earlier word. The output supplies
one word for every possible child, together with their joint root mean
square bound. No independence between the old word and the fresh
residue coordinates is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {R : ℕ → ℝ}
    {U : Ultrafilter ℕ} {A : EntropyState e R U}

structure EntropyLayer (A : EntropyState e R U) where
  S : Type
  [finiteSlots : Fintype S]
  J : S → Type
  [finiteCells : ∀ s, Fintype (J s)]
  I : ∀ s, J s → Type
  [finiteLabels : ∀ s j, Fintype (I s j)]
  [twoLabels : ∀ s j, Nontrivial (I s j)]
  p : Labels J I → Ideal (𝓞 K)
  [finiteResidues : ∀ l, Fintype (𝓞 K ⧸ p l)]
  [twoResidues : ∀ l, Nontrivial (𝓞 K ⧸ p l)]
  nonzero : ∀ l, p l ≠ ⊥
  old : ∀ l, IsCoprime A.q (p l)
  pairwise : Pairwise (fun i j => IsCoprime (p i) (p j))
  x : ∀ s, J s → ℝ
  v : S → ℝ
  mass_pos : ∀ s, 0 < v s
  norm_pos : ∀ s j, 0 < x s j
  mass_le : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j
  lower : ∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ)
  upper : ∀ s j i, (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j
  small_cell : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹
  small : ∑ s, (v s)⁻¹ ≤ 1/12
  η : ℝ
  θ : ℝ
  δ : ℝ
  factor_nonneg : 0 ≤ η
  retention_pos : 0 < θ
  cost_nonneg : 0 ≤ δ
  geometry : ∀ j, RowExtension A (chosenIdeals p j) η
  charge : ∀ j, nextError (chosenIdeals p j) (fun s => 2 * x s (j s))
    (Fintype.card (geometry j).target.V) A.cap θ A.budget ≤ δ

attribute [instance] EntropyLayer.finiteSlots EntropyLayer.finiteCells EntropyLayer.finiteLabels
  EntropyLayer.twoLabels EntropyLayer.finiteResidues EntropyLayer.twoResidues

variable (B : EntropyLayer A)

abbrev EntropyLayer.Child := ∀ s, B.J s

def EntropyLayer.prob : B.Child → ℝ := tupleWeight B.I B.x

theorem EntropyLayer.law : (∑ j, B.prob j) = 1 ∧ ∀ j, 0 ≤ B.prob j :=
  tupleWeight_law B.x B.norm_pos fun s => (B.mass_pos s).trans_le (B.mass_le s)

def EntropyLayer.child (j : B.Child) : EntropyState e R U :=
  (B.geometry j).successor (fun i => B.nonzero (chooseLabel j i))
    (fun i => B.old (chooseLabel j i)) (chosenIdeals_coprime B.p B.pairwise j)
    (fun s => 2 * B.x s (j s)) (fun s i => B.upper s (j s) i) B.θ

def EntropyLayer.factor : ℝ := Real.sqrt B.η

def EntropyLayer.surcharge : ℝ :=
  Real.sqrt B.η * Real.sqrt (4 * Real.sqrt (12 * ∑ s, (B.v s)⁻¹)) + B.δ

theorem EntropyLayer.surcharge_nonneg : 0 ≤ B.surcharge :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) B.cost_nonneg

set_option maxHeartbeats 3500000 in
theorem EntropyLayer.extend (hR : Tendsto R (U : Filter ℕ) atTop) (w : EntropyWord A) :
    ∃ f : ∀ j, EntropyWord (B.child j),
      Real.sqrt (∑ j, B.prob j * (f j).error) ≤
        B.factor * Real.sqrt w.error + B.surcharge := by
  have hstep (j : B.Child) : ∃ w' : EntropyWord (B.child j),
      Real.sqrt w'.error ≤ Real.sqrt (B.η *
        penaltyError A.q (chosenIdeals B.p j) e A.law A.ne
          (fun i => B.nonzero (chooseLabel j i)) A.W A.site w.pick) + B.δ := by
    obtain ⟨z,hz⟩ := (B.geometry j).extend_word
      (fun i => B.nonzero (chooseLabel j i)) (fun i => B.old (chooseLabel j i))
      (chosenIdeals_coprime B.p B.pairwise j) (fun s => 2 * B.x s (j s))
      (fun s i => B.upper s (j s) i) B.retention_pos hR w
    exact ⟨z,hz.trans (add_le_add le_rfl (B.charge j))⟩
  choose f hf using hstep
  let _ := quotientAlphabet A.ne
  exact ⟨f,A.sampled.cell_error_bound A.q B.p (A.sampled.stationary A.bounded A.boundary hR)
    A.positive A.ne B.nonzero B.old B.pairwise B.x B.v B.mass_pos B.norm_pos B.mass_le
    B.lower B.upper B.small_cell B.small A.W A.nonneg A.mean A.site w.pick w.measurable
    (fun y => w.bound _ (w.mem y)) (fun j => (f j).error) B.factor_nonneg B.cost_nonneg hf⟩

end SarnakK.OrdinaryLaw
