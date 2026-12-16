module

public import SarnakK.LawEntropyBatch
public import SarnakK.LawEntropyRate
public import SarnakK.LawEntropyRecord

/-!
# Building an actual entropy layer from numerical and geometric bounds

The stage input contains neither messages nor a hypothesized information
estimate. Its geometry may depend on the old state, but the fresh slots
and the numerical constants can be shared across the entire level.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {X : EntropySlots K} {M g D T η : ℝ}

def EntropySlots.publicCost (X : EntropySlots K) (q : Ideal (𝓞 K)) (j : X.Tuple) : ℝ :=
  Real.log (2 * (Ideal.absNorm q : ℝ)) + X.logResidues j

theorem EntropySlots.publicCost_nonneg (X : EntropySlots K) (q : Ideal (𝓞 K))
    (hq : q ≠ ⊥) (j : X.Tuple) : 0 ≤ X.publicCost q j := by
  let _ := quotientAlphabet hq
  rw [EntropySlots.publicCost,EntropySlots.logResidues,← public_cost q (chosenIdeals X.ideals j)]
  refine Real.log_nonneg ?_
  have h : 1 ≤ Fintype.card ((𝓞 K ⧸ q) × (∀ l, 𝓞 K ⧸ chosenIdeals X.ideals j l)) :=
    Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast h)

structure EntropyPacket (A : EntropyState e R U) (X : EntropySlots K)
    (M g D T η : ℝ) where
  old : ∀ l, IsCoprime A.q (X.ideals l)
  pairwise : Pairwise (fun l r => IsCoprime (X.ideals l) (X.ideals r))
  small : ∑ s, (X.v s)⁻¹ ≤ 1/12
  factor_nonneg : 0 ≤ η
  geometry : ∀ j, RowExtension A (chosenIdeals X.ideals j) η
  distortion : 1 ≤ D
  size : ∀ j, Fintype.card A.V * X.spanSize j ≤ D * Fintype.card (geometry j).target.V
  penalty : ∀ j, X.penalty j ≤ T
  price : 8 * D * T ≤ Real.exp (g / 10)
  residues : ∀ j, M * T^2 * (1 + X.publicCost A.q j) ≤
    Fintype.card (geometry j).target.V * Real.exp (-nextRate g) / 2

variable (B : EntropyPacket A X M g D T η) (h : A.Rate M g)

include h in
theorem EntropyPacket.charge (j : X.Tuple) :
    nextError (chosenIdeals X.ideals j) (fun s => 2 * X.x s (j s))
      (Fintype.card (B.geometry j).target.V) A.cap (retain g) A.budget ≤
        infoCharge g (Fintype.card X.S) := by
  let Z := fun s i => 𝓞 K ⧸ X.p s (j s) i
  let N := fun s => 2 * X.x s (j s)
  have hd := B.distortion
  have hr : (∏ s, slotPenalty Z N s) ≤ T :=
    (X.rowRatio_rest j).trans (B.penalty j)
  have hr₀ : 0 ≤ ∏ s, slotPenalty Z N s :=
    Finset.prod_nonneg fun s _ => slotPenalty_nonneg Z N
      (fun t => mul_nonneg (by norm_num) (X.norm_pos _ _).le) s
  have hp := (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8 * D)).trans B.price
  unfold nextError
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  exact retention_error _ (by positivity) (X.spanSize_pos j).le hr₀ h.cost (B.size j) hp

def EntropyPacket.layer (h : A.Rate M g) : EntropyLayer A where
  S := X.S
  J := X.J
  I := X.I
  p := X.ideals
  finiteResidues := fun l => X.finiteResidues l.1 l.2.1 l.2.2
  twoResidues := fun l => X.twoResidues l.1 l.2.1 l.2.2
  nonzero := X.ne
  old := B.old
  pairwise := B.pairwise
  x := X.x
  v := X.v
  mass_pos := X.mass_pos
  norm_pos := X.norm_pos
  mass_le := X.mass_le
  lower := X.norm_lower
  upper := X.norm_upper
  small_cell := X.small_cell
  small := B.small
  η := η
  θ := retain g
  δ := infoCharge g (Fintype.card X.S)
  factor_nonneg := B.factor_nonneg
  retention_pos := Real.exp_pos _
  cost_nonneg := infoCharge_nonneg _ _
  geometry := B.geometry
  charge := B.charge h

theorem EntropyPacket.child_rate (j : X.Tuple) :
    ((B.layer h).child j).Rate (M * T^2) (nextRate g) := by
  have hT := (X.penalty_one j).trans (B.penalty j)
  refine h.advance B.distortion hT (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (X.count_le_span j B.small) (X.publicCost_nonneg A.q A.ne j)
    (B.size j) B.price (B.residues j) ?_ le_rfl
  exact mul_le_mul_of_nonneg_left ((X.weightCap_le j).trans
    (pow_le_pow_left₀ (zero_le_one.trans (X.penalty_one j)) (B.penalty j) _)) A.cap_nonneg

end SarnakK.OrdinaryLaw
