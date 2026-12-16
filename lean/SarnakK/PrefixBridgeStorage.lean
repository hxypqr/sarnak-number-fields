module

public import SarnakK.PrefixBridgeSchedule
public import SarnakK.RowBridgeStorage

/-!
# Storage from the aligned blocks of each prefix

The decoder uses the common starting residue, an offset per prefix
and a record for each possible tile. Only the product of the prefix
multiplier with the requested site has to lie inside the prescribed
enlargement.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {ι : Type} {D : PrefixBundle e ι}

structure PrefixStorage (D : PrefixBundle e ι) where
  W : PrefixResidues D
  q : Ideal (𝓞 K)
  ne : q ≠ ⊥
  [residue : Fintype (𝓞 K ⧸ q)]
  le : ∀ i, q ≤ W.q i
  H : ι → ℕ
  pos : ∀ i, 0 < H i
  M : ℝ
  nonneg : 0 ≤ M
  a : ∀ i, ModRing K (H i)
  J : ι → Type
  [codes : ∀ i, Fintype (J i)]
  [hasCode : ∀ i, Nonempty (J i)]
  f : ∀ i, J i → ↥(cube e (H i)) → ℝ
  bound : ∀ i j x, |f i j x| ≤ 1
  pick : ∀ i, TimedOrbit K → J i
  aligned : ∀ i, D.C i = alignWord e (aligned_modulus_ne K (pos i)) (a i)
    Subtype.val (cube_transversal e (pos i)) (fun z => f i (pick i z))

variable (B : PrefixStorage D)

def PrefixStorage.cards : PrefixCards D where
  W := B.W
  q := B.q
  ne := B.ne
  residue := B.residue
  le := B.le
  J i := WindowCode e (B.H i) B.M (B.J i)
  codes i := by
    letI := B.codes i
    unfold WindowCode
    infer_instance
  hasCode i := by
    let _ := B.hasCode i
    exact ⟨⟨⟨_,tile_position e (B.pos i) 0⟩,fun _ => Classical.choice (B.hasCode i)⟩⟩
  f i := windowWord e (B.pos i) (D.d i) B.M (B.f i)
  bound i := windowWord_bound e (B.pos i) (D.d i) B.M (B.bound i)
  pick y i := windowPick e (B.pos i) (B.a i) B.M (B.pick i) (timedDilate e (D.d i) y)

theorem PrefixStorage.decodes {P : ℕ}
    (h : ∀ i, ∀ x ∈ cube e P, D.d i * x ∈ centredBox e (B.M * B.H i)) (μ : Measure Y) :
    B.cards.decodes P μ := by
  refine Eventually.of_forall fun y x hx i => ?_
  rw [B.aligned]
  exact windowWord_shift e (B.pos i) (B.a i) (D.d i) B.nonneg (B.f i) (B.pick i)
    (timedDilate e (D.d i) y) (h i x hx)

variable [Fintype ι] [Nonempty ι]

def PrefixStorage.cost : ℝ :=
  letI := B.codes
  Real.log (Ideal.absNorm B.q) + ∑ i, (Real.log ((cube e (B.H i)).card : ℝ) +
    (tiles e (B.M + 1)).card * Real.log (Fintype.card (B.J i)))

theorem PrefixStorage.cost_eq : B.cards.book.cost = B.cost := by
  let _ := B.codes
  let _ := B.hasCode
  change Real.log (Ideal.absNorm B.q) +
    (∑ i, Real.log (Fintype.card (WindowCode e (B.H i) B.M (B.J i)))) = _
  unfold cost
  refine congrArg (Real.log (Ideal.absNorm B.q) + ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact windowCode_cost (J := B.J i) e (B.pos i) B.M

end SarnakK.OrdinaryLaw
