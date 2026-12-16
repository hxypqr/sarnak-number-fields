module

public import SarnakK.RowBridgeSquares
public import SarnakK.RowBridgeCRT
public import SarnakK.RecordFit
public import SarnakK.IdealPair

/-!
# Prefix removal on a sliding cube

A single residue stores the weights of every prefix at every site.
Words from different prefixes may have different alphabets and
completely dependent selectors. A nonuniform distribution of prefixes
can be included in the weights.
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
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}
open RecordFit

structure PrefixBook (K : Type) [Field K] [NumberField K] where
  q : Ideal (𝓞 K)
  ne : q ≠ ⊥
  [residue : Fintype (𝓞 K ⧸ q)]
  I : Type
  [indices : Fintype I]
  [inh : Nonempty I]
  J : I → Type
  [codes : ∀ i, Fintype (J i)]
  [hasCode : ∀ i, Nonempty (J i)]
  w : (𝓞 K ⧸ q) → I → ℝ
  f : ∀ i, J i → 𝓞 K → ℝ
  pos : ∀ z i, 0 ≤ w z i
  bound : ∀ i j x, |f i j x| ≤ 1

variable (B : PrefixBook K)

abbrev PrefixBook.Code := (𝓞 K ⧸ B.q) × (∀ i, B.J i)

@[instance_reducible] def PrefixBook.codeType : Fintype B.Code := by
  let _ := B.residue
  let _ := B.indices
  let _ := B.codes
  unfold Code
  infer_instance

theorem PrefixBook.inhabited : Nonempty B.Code :=
  ⟨(0,fun i => Classical.choice (B.hasCode i))⟩

def PrefixBook.cost : ℝ :=
  letI := B.indices
  letI := B.codes
  Real.log (Ideal.absNorm B.q) + ∑ i, Real.log (Fintype.card (B.J i))

theorem PrefixBook.cost_eq :
    letI := B.codeType
    Real.log (Fintype.card B.Code) = B.cost := by
  let _ := B.residue
  let _ := B.indices
  let _ := B.codes
  let _ := B.hasCode
  change Real.log (Fintype.card ((𝓞 K ⧸ B.q) × (∀ i, B.J i))) = _
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun i _ => by positivity),ideal_quotient_card]
  rfl

def PrefixBook.word (c : B.Code) (x : 𝓞 K) : ℝ :=
  letI := B.indices
  prefixValue (B.w (c.1 + Ideal.Quotient.mk B.q x)) (fun i => B.f i (c.2 i) x)

theorem PrefixBook.word_bound (c : B.Code) (x : 𝓞 K) : |B.word c x| ≤ 1 := by
  let _ := B.indices
  let _ := B.inh
  exact abs_prefixValue_le _ _ (B.pos _) (fun i => B.bound i (c.2 i) x)

def PrefixBook.defect (z : 𝓞 K ⧸ B.q) : ℝ :=
  letI := B.indices
  |1 - common (B.w z)|

def PrefixBook.variance : ℝ :=
  letI := B.residue
  𝔼 z : 𝓞 K ⧸ B.q, (B.defect z)^2

theorem PrefixBook.defect_le :
    letI := B.residue
    (𝔼 z, B.defect z) ≤ Real.sqrt B.variance := by
  let _ := B.residue
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ B.defect
    (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Fintype.expect_const] at h
  exact Real.le_sqrt_of_sq_le h

def PrefixBook.encode (e : Coordinates K) (pick : Y → ∀ i, B.J i) (y : Y) : B.Code :=
  (readIdeal e B.q B.ne y.2,pick y)

def PrefixBook.inputLoss (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)
    (ν : Measure Y) (pick : Y → ∀ i, B.J i) (y : Y) : ℝ :=
  letI := B.indices
  𝔼 x ∈ cube e P, traceWeight e T (timedShift e x y) *
    fit (B.w (readIdeal e B.q B.ne y.2 + Ideal.Quotient.mk B.q x))
      (fun i => B.f i (pick y i) x) (-clipped ν 0 (timedShift e x y))

theorem PrefixBook.inputLoss_nonneg (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)
    (ν : Measure Y) (pick : Y → ∀ i, B.J i) (y : Y) :
    0 ≤ B.inputLoss e T P ν pick y := by
  let _ := B.indices
  exact Finset.expect_nonneg fun x _ =>
    mul_nonneg (traceWeight_nonneg _ _ _) (Finset.expect_nonneg fun i _ =>
      mul_nonneg (B.pos _ i) (sq_nonneg _))

theorem PrefixBook.square_le (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)
    (ν : Measure Y) (pick : Y → ∀ i, B.J i) (y : Y) :
    blockSquare e T P ν (B.word (B.encode e pick y)) y ≤
      B.inputLoss e T P ν pick y + prefixCost e T P B.ne B.defect y := by
  let _ := B.indices
  let _ := B.inh
  unfold blockSquare inputLoss prefixCost
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (traceWeight_nonneg _ _ _)
  let v := clipped ν 0 (timedShift e x y)
  have hv : |-v| ≤ 1 := by rw [abs_neg]; exact clipped_bound _ _ _
  have h := prefixValue_error (B.w (readIdeal e B.q B.ne y.2 + Ideal.Quotient.mk B.q x))
    (fun i => B.f i (pick y i) x) (-v) (B.pos _) hv
  rw [sub_neg_eq_add] at h
  exact h

end SarnakK.OrdinaryLaw
