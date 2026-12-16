module

public import SarnakK.RaisingBridgeKernel

/-!
# Realizing the change of law on actual finite observations

A state is a sampled starting block of positive mass. The index of a
row records that state, its prime, its residue and the dictionary word.
Summing over states automatically averages over conditioning atoms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped Classical

variable {X D O : Type} [Fintype X] [Fintype D] {R L : D → Type}
    [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]

structure LabelData (X : Type) [Fintype X] {D : Type} [Fintype D]
    (R L : D → Type) [∀ d, Fintype (R d)] where
  p : X → ℝ
  w : D → ℝ
  b : ∀ d, X → R d
  a : ∀ d, X → L d
  u : ∀ d, R d → ℝ
  fallback : ∀ d, L d
  hp : ∀ x, 0 < p x
  hw : ∀ d, 0 ≤ w d
  hu : ∀ d v, 0 < u d v
  pSum : ∑ x, p x = 1
  wSum : ∑ d, w d = 1
  uSum : ∀ d, ∑ v, u d v = 1

variable (F : LabelData X R L) (o : X → O)

def LabelData.label (d : D) (x : X) := (F.b d x,F.a d x)
def LabelData.singleWeight (i : ResidueIndex X R) := F.p i.1 * F.w i.2.1
def LabelData.residueLaw (i : ResidueIndex X R) :=
  posterior F.p (F.b i.2.1) o i.1 i.2.2
def LabelData.reference (i : ResidueIndex X R) := F.u i.2.1 i.2.2
def LabelData.pairWeight (i : PairIndex X R L) := F.p i.1 * (F.w i.2.1 * F.w i.2.2.1)
def LabelData.joint (i : PairIndex X R L) :=
  F.pairWeight i * posterior F.p (fun x => (F.label i.2.2.1 x,F.label i.2.1 x)) o i.1 i.2.2.2

omit [∀ d, Fintype (L d)] in
theorem LabelData.mass_one (f : ResidueIndex X R → ℝ)
    (h : ∀ x d, ∑ v, f (x,⟨d,v⟩) = 1) :
    ∑ i, F.singleWeight i * f i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma, LabelData.singleWeight, ← Finset.mul_sum, h,
    mul_one, F.wSum, F.pSum]

omit [∀ d, Fintype (L d)] in
theorem LabelData.deficit_eq :
    (∑ i, F.singleWeight i * (F.residueLaw o i * log (F.residueLaw o i / F.reference i))) =
      ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma, LabelData.singleWeight, LabelData.residueLaw,
    LabelData.reference, residueKL, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun v _ => ?_
  ring

structure OverlapBounds (ι : Type) where
  L : ι → ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  M : ℝ
  hA : 0 ≤ A
  hC : 0 ≤ C
  hL : ∀ i, 0 ≤ L i
  hLA : ∀ i, L i ≤ A

def sampledExperiment (F : LabelData X R L) (o : X → O)
    (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J) :
    LiftExperiment (PairIndex X R L) (LabelIndex X R L) (ResidueIndex X R) where
  left := labelLeft
  right := labelRight
  residue := labelResidue
  kernel := rowKernel F.p F.b F.a o F.fallback
  base := F.singleWeight
  actual := F.residueLaw o
  uniform := F.reference
  pairs := F.joint o
  weight := F.pairWeight
  overlap := T.L
  A := T.A
  B := T.B
  C := T.C
  M := T.M
  I := I
  D := J
  hA := T.hA
  hC := T.hC
  hk := fun i => conditionalRow_nonneg F.p (F.b i.2.1) (F.a i.2.1) o (F.fallback i.2.1)
    F.hp i.1 i.2.2.1 i.2.2.2
  hk1 := rowKernel_sum F.p F.b F.a o F.fallback
  hm := fun i => mul_nonneg (F.hp i.1).le (F.hw i.2.1)
  hp := fun i => (posterior_law F.p (F.b _) o (fun x => (F.hp x).le) (F.hp i.1)).1 _
  hu := fun i => F.hu i.2.1 i.2.2
  h₁ := F.mass_one _ (fun x d => (posterior_law F.p (F.b d) o (fun t => (F.hp t).le) (F.hp x)).2)
  h₂ := F.mass_one _ (fun _ d => F.uSum d)
  deficit := (F.deficit_eq o).trans_le hJ
  hw := fun i => mul_nonneg (F.hp i.1).le (mul_nonneg (F.hw i.2.1) (F.hw i.2.2.1))
  hP := fun i => mul_nonneg (mul_nonneg (F.hp _).le (mul_nonneg (F.hw _) (F.hw _)))
    ((posterior_law F.p (fun x => (F.label i.2.2.1 x,F.label i.2.1 x)) o
      (fun x => (F.hp x).le) (F.hp i.1)).1 i.2.2.2)
  hL := T.hL
  hLA := T.hLA

variable (T : OverlapBounds (PairIndex X R L)) (I J : ℝ)
    (hJ : ∑ d, F.w d * residueKL F.p (F.b d) o (F.u d) ≤ J)

theorem sampled_label_law (i : LabelIndex X R L) :
    (sampledExperiment F o T I J hJ).labelLaw i =
      posterior F.p (F.label i.2.1) o i.1 i.2.2 :=
  conditionalRow_joint F.p (F.b i.2.1) (F.a i.2.1) o (F.fallback i.2.1) F.hp
    i.1 i.2.2.1 i.2.2.2

theorem sampled_independent (i : PairIndex X R L) :
    (sampledExperiment F o T I J hJ).independent i = F.pairWeight i *
      (posterior F.p (F.label i.2.2.1) o i.1 i.2.2.2.1 *
       posterior F.p (F.label i.2.1) o i.1 i.2.2.2.2) := by
  unfold LiftExperiment.independent productLabel
  rw [sampled_label_law, sampled_label_law]
  rfl

end SarnakK.PrimeTransfer
