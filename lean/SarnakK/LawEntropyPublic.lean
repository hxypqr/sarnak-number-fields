module

public import SarnakK.LawEntropyAligned
public import SarnakK.LawEntropyFit
public import SarnakK.IdealMoment

/-!
# The row tests indexed by actual prefix and suffix tuples

The public modulus is allowed to depend on both tuples. It is only
used after averaging has given a common suffix. The scalar bound
depends on the seed, the entropy schedule, the normalization ratios
and the two atom budgets.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K L : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {n : ℕ} (H : EntropySchedule e R U n)

structure EntropyPublic (A : EntropyState e R U) where
  q : Ideal (𝓞 K)
  ne : q ≠ ⊥
  W : (𝓞 K ⧸ q) → ℝ
  refines : q ≤ A.q
  same : ∀ y, W (Ideal.Quotient.mk q y) = A.value y

variable {A : EntropyState e R U} (P : EntropyPublic A)

theorem EntropyPublic.factor (z) : P.W z = A.W (Ideal.Quotient.factor P.refines z) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.factor_mk]
  exact P.same x

theorem EntropyPublic.nonneg (z) : 0 ≤ P.W z := (P.factor z).symm ▸ A.nonneg _

theorem EntropyPublic.bound (z) : P.W z ≤ A.cap := (P.factor z).symm ▸ A.bound _

theorem EntropyPublic.invariant (t) (ht : IsUnit t) (z) : P.W (t * z) = P.W z := by
  rw [P.factor,P.factor,map_mul,A.invariant _ (ht.map _)]

theorem EntropyPublic.mean [Fintype (𝓞 K ⧸ P.q)] : (𝔼 z, P.W z) ≤ 1 := by
  let _ := quotientAlphabet A.ne
  simp only [P.factor]
  exact (uniform_factor_mean _ (Ideal.Quotient.factor_surjective P.refines) A.W).trans_le A.mean

theorem EntropySlots.norm_lower (A : EntropySlots K) (s j i) :
    A.x s j ≤ (Ideal.absNorm (A.ideals ⟨s,⟨j,i⟩⟩) : ℝ) := by
  have h := A.lower s j i
  rw [ideal_quotient_card] at h
  exact h

theorem EntropySlots.norm_upper (A : EntropySlots K) (s j i) :
    (Ideal.absNorm (A.ideals ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * A.x s j := by
  have h := A.upper s j i
  rw [ideal_quotient_card] at h
  exact h

set_option maxHeartbeats 6000000 in
theorem EntropySchedule.public_rows (hR : Tendsto R (U : Filter ℕ) atTop)
    {A₀ : EntropyState e R U} (h0 : H.history 0 = EntropyHistory.start A₀)
    {E : ℝ} (h : ∃ g : EntropyWord A₀, g.error ≤ E) (m : ℕ) (hm : m ≤ n)
    (C : EntropyLayout (EntropyHistory.start A₀) (H.history m))
    (D : EntropyLayout (H.history m) (H.history n))
    {η ξ ζ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ)
    (lo : ∀ i, EntropySlice ((H.history m).state i) ξ)
    (up : ∀ i, EntropySlice ((H.history n).state i) ζ)
    (pub : ∀ j : C.slots.Tuple, D.slots.Tuple → EntropyPublic (lo (C.baseIndex j)).state)
    [Fintype L] [DecidableEq L] (P : L → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ P l)]
    (hN : ∀ i, P i ≠ ⊥)
    (hc : ∀ j i, IsCoprime ((lo j).state.q) (D.slots.ideals i))
    (hC : ∀ j i, IsCoprime ((lo j).state.q) (P i))
    (hp : Pairwise (fun i j => IsCoprime (D.slots.ideals i) (D.slots.ideals j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (hsmall : ∑ s, (D.slots.v s)⁻¹ ≤ 1/12)
    {T : D.slots.Tuple → Type} [∀ b, Fintype (T b)] [∀ b, Nonempty (T b)]
    (f : ∀ b, T b → L) {δ : ℝ}
    (hδ : ∀ i, bandAtom D.slots.prob f i * Ideal.absNorm (P i) ≤ δ) :
    ∃ b, ∃ a : ∀ j, EntropyWord (lo (C.baseIndex j)).state,
      ∃ w : ∀ j, EntropyWord (up (D.suffix.join (C.baseIndex j,D.index b))).state,
      ∑ j, C.slots.prob j *
        rowWordCost e (lo (C.baseIndex j)).state.law (pub j b).ne
          (chosenIdeals D.slots.ideals b) (fun i => P (f b i))
          (fun i => D.slots.ne (chooseLabel b i)) (fun i => hN (f b i))
          (pub j b).W (lo (C.baseIndex j)).state.site (a j).pick η (w j).error ≤
      mixedCost η (12 * ∑ s, (D.slots.v s)⁻¹) δ
        (ζ * (H.bound (Real.sqrt E) n)^2) (ξ * (H.bound (Real.sqrt E) m)^2) := by
  let A := D.slots
  obtain ⟨b,a,w,he⟩ := H.fit_rows hR h0 h m hm D.suffix hη hξ hζ lo up
    A.ideals P A.ne hN hc hC hp hP A.x A.v A.mass_pos A.norm_pos A.mass_le
    A.norm_lower A.norm_upper A.small_cell hsmall f hδ D.index D.prob
  refine ⟨b,fun j => a (C.baseIndex j),fun j => w (C.baseIndex j),?_⟩
  refine le_trans (le_of_eq ?_) he
  let cost (i : (H.history m).Index) :=
    rowWordCost e (lo i).state.law (lo i).state.ne (chosenIdeals A.ideals b)
      (fun t => P (f b t)) (fun t => A.ne (chooseLabel b t)) (fun t => hN (f b t))
      (lo i).state.W (lo i).state.site (a i).pick η (w i).error
  refine Eq.trans ?_ (C.base_sum cost)
  refine Finset.sum_congr rfl fun j _ => congrArg (C.slots.prob j * ·) ?_
  let B := (lo (C.baseIndex j)).state
  exact B.sampled.rowWordCost_lift (pub j b).ne B.ne (pub j b).W B.W (pub j b).same
    B.site (a (C.baseIndex j)).pick _ _ _ _ η _

end SarnakK.OrdinaryLaw
