module

public import SarnakK.RowBridgeFlags

/-!
# Replacing the row flags of an arbitrary finite set of primes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] (r : ∀ i, V → Z i)
    (f : (I → Finset V) → ℝ) {M : ℝ}

def mixFlags (S : Finset I) (z : ∀ i, Z i) (u : ∀ i, V → Z i) (i : I) : Finset V :=
  if i ∈ S then hitSet (r i) (u i) else hitSet (r i) (fun _ => z i)

def mixMean (S : Finset I) : ℝ :=
  𝔼 z : (∀ i, Z i), 𝔼 u : (∀ i, V → Z i), f (mixFlags r S z u)

theorem mixMean_before {S : Finset I} {i : I} (hi : i ∉ S) :
    mixMean r f S = 𝔼 z : (∀ i, Z i), 𝔼 u : (∀ i, V → Z i), 𝔼 a : Z i,
      f (Function.update (mixFlags r S z u) i (hitSet (r i) (fun _ => a))) := by
  rw [mixMean,← expect_resample (Z := Z) (fun z => 𝔼 u, f (mixFlags r S z u)) i]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun a _ => ?_
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp only [mixFlags,hi,ite_false,Function.update_self]
  · rw [Function.update_of_ne hj]
    simp only [mixFlags,Function.update_of_ne hj]

theorem mixMean_after (S : Finset I) (i : I) :
    mixMean r f (insert i S) = 𝔼 z : (∀ i, Z i), 𝔼 u : (∀ i, V → Z i), 𝔼 b : V → Z i,
      f (Function.update (mixFlags r S z u) i (hitSet (r i) b)) := by
  unfold mixMean
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [← expect_resample (Z := fun i => V → Z i) (fun u => f (mixFlags r (insert i S) z u)) i]
  refine Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun b _ => ?_
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp only [mixFlags,Finset.mem_insert_self,ite_true,Function.update_self]
  · rw [Function.update_of_ne hj]
    simp only [mixFlags,Finset.mem_insert,hj,false_or,Function.update_of_ne hj]

theorem mixMean_step (hr : ∀ i, Function.Injective (r i))
    (hM : 0 ≤ M) (hf : ∀ W, |f W| ≤ M) {S : Finset I} {i : I} (hi : i ∉ S) :
    |mixMean r f S - mixMean r f (insert i S)| ≤
      4 * M * ((Fintype.card V : ℝ) ^ 2 / (Fintype.card (Z i) : ℝ) ^ 2) := by
  rw [mixMean_before r f hi,mixMean_after,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ => ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ => ?_)
  exact flag_comparison (hr i) (fun W => f (Function.update (mixFlags r S z u) i W))
    hM (fun _ => hf _)

theorem mixMean_bound (hr : ∀ i, Function.Injective (r i))
    (hM : 0 ≤ M) (hf : ∀ W, |f W| ≤ M) (S : Finset I) :
    |mixMean r f ∅ - mixMean r f S| ≤
      ∑ i ∈ S, 4 * M * ((Fintype.card V : ℝ) ^ 2 / (Fintype.card (Z i) : ℝ) ^ 2) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi h =>
    rw [Finset.sum_insert hi,add_comm]
    exact (abs_sub_le _ (mixMean r f S) _).trans
      (add_le_add h (mixMean_step r f hr hM hf hi))

theorem replace_flags (hr : ∀ i, Function.Injective (r i))
    (hM : 0 ≤ M) (hf : ∀ W, |f W| ≤ M) :
    |(𝔼 z : (∀ i, Z i), f (fun i => hitSet (r i) (fun _ => z i))) -
      𝔼 u : (∀ i, V → Z i), f (fun i => hitSet (r i) (u i))| ≤
      ∑ i, 4 * M * ((Fintype.card V : ℝ) ^ 2 / (Fintype.card (Z i) : ℝ) ^ 2) := by
  have hz (z u) : mixFlags r ∅ z u = (fun i => hitSet (r i) (fun _ => z i)) := by
    funext i
    simp [mixFlags]
  have hu (z u) : mixFlags r Finset.univ z u = (fun i => hitSet (r i) (u i)) := by
    funext i
    simp [mixFlags]
  simpa only [mixMean,hz,hu,Fintype.expect_const] using mixMean_bound r f hr hM hf Finset.univ

end SarnakK.RecordFit
