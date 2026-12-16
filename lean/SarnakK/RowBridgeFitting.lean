module

public import SarnakK.RowBridgeScale

/-!
# From scalar norm and volume conditions to one joint fitting table
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.CellLaw
open scoped NumberField

variable {K T : Type} [Field K] [NumberField K] [Fintype T] [DecidableEq T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
    {V : Type} [Fintype V] (v : V → 𝓞 K)
variable [Nonempty V] [Nonempty T] [∀ s, Nontrivial (I s)]
    [∀ l, Nontrivial (𝓞 K ⧸ p l)] {B J L : Type} [Fintype B] [Nonempty B]
    [Fintype J] [Nonempty J] [Fintype L] {M : ℝ}

set_option maxHeartbeats 3700000 in
theorem ideal_fitting_table (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (hc : ∀ l i, IsCoprime (p l) (P i))
    (hv : Function.Injective v) (hd : RowSeparation p P v)
    (s : RowScale p P M (Fintype.card V))
    (u : L → 𝓞 K) {a : (∀ s, I s) → 𝓞 K} {f : T → 𝓞 K}
    (R : ∀ d, RowCover (rowModulus p d) (a d) v u)
    (E : ∀ i, RowCover (P i) (f i) v u)
    (W : B → V → ℝ) (hw : ∀ b x, 0 ≤ W b x) (hb : ∀ b x, W b x ≤ M)
    (hm : ∀ x, (𝔼 b, W b x) ≤ 1)
    (C : (∀ s, I s) → J → V → ℝ) (F : T → J → V → ℝ)
    (hC : ∀ d j x, |C d j x| ≤ 1) (hF : ∀ i j x, |F i j x| ≤ 1) :
    HasFittingTable (required P v) W (compositeVector (required p v))
      (fun b => compositeTest (required p v) (W b)) C F
      (s.price (Fintype.card (J × J)) (Fintype.card L)) := by
  let n := Fintype.card (J × J)
  let H := Fintype.card L
  let Z := fun l => 𝓞 K ⧸ p l
  let U := fun d => suffixPenalty Z d n H s.cells.b s.cells.t
  let T₁ := fun _ : ∀ j, I j => primeBudget n s.band.b s.band.t 0 1
  let V₁ := fun _ : T => clipPenalty Z n H s.cells.b s.cells.t s.θ
  let O := fun _ : T => primeBudget n s.band.b s.band.t (Fintype.card T : ℝ)⁻¹ 1
  have he : s.price n H = comparisonCost (𝔼 d, U d) (𝔼 d, T₁ d) (𝔼 i, V₁ i) (𝔼 i, O i) := by
    simp only [T₁,V₁,O,Fintype.expect_const]
    rfl
  have hA (i : _) (j : I i) : (Fintype.card (𝓞 K ⧸ p ⟨i,j⟩) : ℝ) ≤ s.A i := by
    rw [ideal_quotient_card]
    exact s.hA i j
  let D := suffixRow (required p v) W hw hm
  let G := topRow (required P v) W hw hm
  have hD (d) : CongruentRow (D d) v (rowModulus p d) := suffixRow_congruent v W hw hm p hp d
  have hG (i) : CongruentRow (G i) v (P i) := topRow_congruent v W hw hm P i
  have hrest (d : ∀ j, I j) : 0 ≤ restBound (fun l => 𝓞 K ⧸ p l) s.A :=
    (restMark_nonneg (fun l => (0 : 𝓞 K ⧸ p l)) d 0).trans
      (restMark_bound (fun l => (0 : 𝓞 K ⧸ p l)) d s.A hA 0)
  rw [he]
  refine fit_concentration _ _ _ _ _ _ hw
    (fun _ _ _ => selectedMark_nonneg _ _ _) (fun b _ _ x => mul_nonneg
      (mul_nonneg (hw b x) (selectedMark_nonneg _ _ _)) (restMark_nonneg _ _ _))
    U T₁ V₁ O ?_ ?_ ?_ ?_
  · intro d
    refine suffix_comparison (required p v) (C d) (hC d) s.A hA
      s.cells.nonneg s.cells.pos s.cells.small W hw hm d ?_ ((hD d).size hv (R d))
      ((hD d).cap hb (hrest d) (s.suffix d))
    rintro z ⟨j,i⟩ hi
    exact (hD d).separated p hv z _ (rowModulus_extra p hp d j i
      (Ne.symm (by simpa [rowKeep] using hi))) (hd.suffix d _ hi)
  · intro d
    refine MarkedRow.top_mean (required P v) (C d) (hC d)
      s.band.nonneg s.band.pos s.band.small (D d) ?_ ?_
    · intro z i
      exact (hD d).separated P hv z i
        (IdealLaw.coprime_all _ (fun j => p ⟨j,d j⟩) (fun j => (hc _ i).symm)).symm
        (hd.mixed d i)
    · intro b z x i
      rw [ideal_quotient_card]
      exact (hD d).cap hb (by positivity) (s.mixed d i) b z x
  · intro i
    refine MarkedRow.suffix_average (required p v) (F i) (hF i) s.A hA
      s.cells.nonneg s.cells.pos s.cells.small (G i) ?_ ((hG i).size hv (E i))
      s.hL s.hθ s.clip ((hG i).cap hb s.hL.le (s.reverse i))
    exact fun z l => (hG i).separated p hv z l (hc l i).symm (hd.reverse i l)
  · intro i
    refine top_omitted (required P v) (F i) (hF i) s.band.nonneg s.band.pos s.band.small
      W hw hm i ?_ ?_
    · exact fun z j hj => (hG i).separated P hv z j (hP hj.symm) (hd.top i j hj)
    · intro b z x j
      rw [ideal_quotient_card]
      exact (hG i).cap hb (by positivity) (s.top i j) b z x

end SarnakK.RecordFit
