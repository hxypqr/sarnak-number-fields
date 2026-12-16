module

public import SarnakK.RaisingBridgeCost
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Positive mixtures of signed dictionary atoms

Zero absorbs unused budget. The coefficients of the represented
expression are nonnegative and their sum is exactly its cost. This
form permits independent choices of atoms in disjoint blocks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U : Set E}

abbrev SignedAtom (U : Set E) (A : E) : Prop := A = 0 ∨ A ∈ U ∨ -A ∈ U

omit [Module ℝ E] in
theorem SignedAtom.neg {A : E} (h : SignedAtom U A) : SignedAtom U (-A) := by
  rcases h with h|h|h
  · exact Or.inl (by rw [h,neg_zero])
  · exact Or.inr (Or.inr (by simpa))
  exact Or.inr (Or.inl h)

theorem SignedAtom.cost {A : E} (h : SignedAtom U A) : WaveCost U 1 A := by
  rcases h with h|h|h
  · exact h.symm ▸ WaveCost.increase zero_le_one WaveCost.zero
  · exact .atom h
  simpa using (WaveCost.atom h).scale (-1)

structure WaveMixture {E : Type} [AddCommGroup E] (U : Set E) where
  index : Type
  finite : Fintype index
  w : index → ℝ
  atom : index → E
  nonneg : ∀ i, 0 ≤ w i
  signed : ∀ i, SignedAtom U (atom i)

attribute [instance] WaveMixture.finite

variable (M N : WaveMixture U)

def WaveMixture.cost := ∑ i, M.w i

def WaveMixture.value := ∑ i, M.w i • M.atom i

def WaveMixture.single {A : E} (h : SignedAtom U A) {a : ℝ} (ha : 0 ≤ a) : WaveMixture U :=
  ⟨Unit,inferInstance,fun _ => a, fun _ => A,fun _ => ha,fun _ => h⟩

def WaveMixture.append : WaveMixture U where
  index := M.index ⊕ N.index
  finite := inferInstance
  w := Sum.elim M.w N.w
  atom := Sum.elim M.atom N.atom
  nonneg := Sum.rec (fun i => M.nonneg i) (fun j => N.nonneg j)
  signed := Sum.rec (fun i => M.signed i) (fun j => N.signed j)

def WaveMixture.neg : WaveMixture U :=
  ⟨M.index,M.finite,M.w,fun i => -M.atom i,M.nonneg,fun i => (M.signed i).neg⟩

def WaveMixture.scale {a : ℝ} (h : 0 ≤ a) : WaveMixture U :=
  ⟨M.index,M.finite,fun i => a * M.w i,M.atom,
    fun i => mul_nonneg h (M.nonneg i),M.signed⟩

omit [Module ℝ E] in
theorem WaveMixture.append_cost : (M.append N).cost = M.cost + N.cost := by
  exact Fintype.sum_sum_type (Sum.elim M.w N.w)

theorem WaveMixture.append_value : (M.append N).value = M.value + N.value := by
  exact Fintype.sum_sum_type (fun i => Sum.elim M.w N.w i • Sum.elim M.atom N.atom i)

theorem WaveMixture.neg_value : M.neg.value = -M.value := by
  simp [WaveMixture.neg,WaveMixture.value,Finset.sum_neg_distrib]
  rfl

omit [Module ℝ E] in
theorem WaveMixture.scale_cost {a : ℝ} (h : 0 ≤ a) : (M.scale h).cost = a * M.cost := by
  simp only [WaveMixture.scale,WaveMixture.cost,Finset.mul_sum]
  rfl

theorem WaveMixture.scale_value {a : ℝ} (h : 0 ≤ a) : (M.scale h).value = a • M.value := by
  simp only [WaveMixture.scale,WaveMixture.value,Finset.smul_sum,mul_smul]
  rfl

omit [Module ℝ E] in
theorem WaveMixture.single_cost {A : E} (h : SignedAtom U A) {a : ℝ} (ha : 0 ≤ a) :
    (WaveMixture.single h ha).cost = a := by
  change (∑ _i : Unit, a) = a
  simp

theorem WaveMixture.single_value {A : E} (h : SignedAtom U A) {a : ℝ} (ha : 0 ≤ a) :
    (WaveMixture.single h ha).value = a • A := by
  change (∑ _i : Unit, a • A) = _
  simp

theorem WaveCost.mixture {a : ℝ} {A : E} (h : WaveCost U a A) :
    ∃ M : WaveMixture U, M.cost = a ∧ M.value = A := by
  induction h with
  | zero =>
    refine ⟨WaveMixture.single (Or.inl rfl) le_rfl,?_⟩
    simp [WaveMixture.single_cost,WaveMixture.single_value]
  | atom h =>
    refine ⟨WaveMixture.single (Or.inr (Or.inl h)) zero_le_one,?_⟩
    simp [WaveMixture.single_cost,WaveMixture.single_value]
  | scale r _ ih =>
    obtain ⟨M,hm,hv⟩ := ih
    rcases le_total 0 r with hr|hr
    · exact ⟨M.scale hr, by rw [M.scale_cost,hm,abs_of_nonneg hr],
        by rw [M.scale_value,hv]⟩
    have hn := neg_nonneg.mpr hr
    refine ⟨M.neg.scale hn,?_,?_⟩
    · rw [WaveMixture.scale_cost,abs_of_nonpos hr]
      exact congrArg (-r * ·) hm
    rw [WaveMixture.scale_value,M.neg_value,hv,neg_smul,smul_neg,neg_neg]
  | sub _ _ ih ij =>
    obtain ⟨M,hm,hv⟩ := ih
    obtain ⟨N,hn,hu⟩ := ij
    exact ⟨M.append N.neg, by rw [M.append_cost,hm]; exact congrArg (_ + ·) hn,
      by rw [M.append_value,N.neg_value,hv,hu,sub_eq_add_neg]⟩
  | increase h _ ih =>
    obtain ⟨M,hm,hv⟩ := ih
    refine ⟨M.append (WaveMixture.single (Or.inl rfl) (sub_nonneg.mpr h)),?_,?_⟩
    · rw [M.append_cost,hm]
      simp [WaveMixture.single_cost]
    rw [M.append_value,hv]
    simp [WaveMixture.single_value]

end SarnakK.PrimeTransfer
