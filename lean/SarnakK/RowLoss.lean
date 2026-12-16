module

public import SarnakK.MessagePairs

/-!
# From pair weights to the mean-square compression loss

The public-atom probability is included in m. At a site of positive
mass the row weights sum to one. No normalization is required at a
site of zero mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {B D V X : Type} [Fintype B] [Fintype D] [Fintype V] [Fintype X]
    {L : D → Type} [∀ d, Fintype (L d)]

private theorem rotate_sum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (u : I → J → K → ℝ) :
    (∑ i, ∑ j, ∑ k, u i j k) = ∑ k, ∑ i, ∑ j, u i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, u i j k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

def rowWeights (m : B → V → ℝ) (q : B → V → D → ℝ) (b : B) (v : V) (d j : D) : ℝ :=
  m b v * q b v d * q b v j

structure RowLaw (m : B → V → ℝ) (q : B → V → D → ℝ) (β : ℝ) : Prop where
  mass : ∀ b v, 0 ≤ m b v
  total : (∑ b, ∑ v, m b v) ≤ 1
  nonneg : ∀ b v d, 0 ≤ q b v d
  normalized : ∀ b v, m b v = 0 ∨ ∑ d, q b v d = 1
  cap : ∀ b v d, q b v d ≤ β
  beta : 0 ≤ β

variable {m : B → V → ℝ} {q : B → V → D → ℝ} {β : ℝ}

theorem RowLaw.total_pairs (h : RowLaw m q β) :
    (∑ j, ∑ b, ∑ d, pairMass (rowWeights m q) b d j) ≤ 1 := by
  refine le_trans (le_of_eq ?_) h.total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold pairMass
  rw [rotate_sum (fun j d v => rowWeights m q b v d j)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases h.normalized b v with he|he
  · simp [rowWeights,he]
  simp only [rowWeights,← Finset.sum_mul,← Finset.mul_sum,he,mul_one]

theorem RowLaw.diagonal_pairs (h : RowLaw m q β) :
    (∑ j, ∑ b, pairMass (rowWeights m q) b j j) ≤ β := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h.total h.beta).trans_eq (one_mul _))
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  unfold pairMass
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  rcases h.normalized b v with he|he
  · simp [rowWeights,he]
  calc
    _ ≤ ∑ j, m b v * q b v j * β := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.cap b v j) (mul_nonneg (h.mass b v) (h.nonneg b v j))
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,he,mul_one]

def rowMean (a : ∀ d, B → X → L d) (f : ∀ d, B → V → L d → ℝ)
    (q : B → V → D → ℝ) (b : B) (v : V) (x : X) : ℝ :=
  ∑ d, q b v d * f d b v (a d b x)

def compressed (p : B → X → ℝ) (a : ∀ d, B → X → L d) (f : ∀ d, B → V → L d → ℝ)
    (q : B → V → D → ℝ) (G : Finset D) (b : B) (v : V) (x : X) : ℝ :=
  ∑ d, q b v d * reading (p b) (a d b) (observed a b G) (f d b v) x

omit [Fintype B] [Fintype V] in
theorem compressed_congr (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (f : ∀ d, B → V → L d → ℝ) (q : B → V → D → ℝ) (G : Finset D)
    (b : B) (v : V) {x y : X} (h : observed a b G x = observed a b G y) :
    compressed p a f q G b v x = compressed p a f q G b v y := by
  unfold compressed
  exact Finset.sum_congr rfl fun d _ =>
    congrArg (q b v d * ·) (reading_congr _ _ _ _ h)

def mse (p : B → X → ℝ) (m : B → V → ℝ) (Y Z : B → V → X → ℝ) : ℝ :=
  ∑ b, ∑ v, ∑ x, m b v * p b x * (Y b v x - Z b v x)^2

theorem mse_eq_pairLoss (p : B → X → ℝ) (a : ∀ d, B → X → L d)
    (f : ∀ d, B → V → L d → ℝ) (q : B → V → D → ℝ) (G : Finset D) (m : B → V → ℝ) :
    mse p m (rowMean a f q) (compressed p a f q G) =
      pairLoss p a f G (rowWeights m q) := by
  let z := rowResidual p a f G
  let u (b : B) (v : V) (j d : D) := rowWeights m q b v d j * rowPair p a f G b v d j
  calc
    _ = ∑ b, ∑ v, ∑ j, ∑ d, u b v j d := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [u,rowPair,Finset.mul_sum]
      rw [rotate_sum (fun j d x => rowWeights m q b v d j *
        (p b x * (z b v d x * z b v j x)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have he : rowMean a f q b v x - compressed p a f q G b v x =
          ∑ d, q b v d * z b v d x := by
        simp only [rowMean,compressed,← Finset.sum_sub_distrib,z,rowResidual,residual,mul_sub]
      rw [he,sq,Finset.mul_sum]
      simp only [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
      unfold rowWeights z
      ring
    _ = _ := by
      rw [rotate_sum (fun b v j => ∑ d, u b v j d)]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

end SarnakK.Information
