module

public import SarnakK.PrefixBridgeBands

/-!
# Resampling one coordinate in the suffix distribution

Swapping the designated coordinate with a fresh draw preserves
the product weights. Bounds uniform in the other coordinates
therefore pass to the original suffix law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] (S : EntropySlots K) (s : S.S)

theorem EntropySlots.prefix_update (f : ∀ i, S.J i → ℝ) (b : S.Tuple) (j : S.J s) :
    (∏ i, f i (Function.update b s j i)) =
      f s j * ∏ i ∈ Finset.univ.erase s, f i (b i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),Function.update_self]
  refine congrArg (f s j * ·) (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

def EntropySlots.prefix_swap : S.Tuple × S.J s ≃ S.Tuple × S.J s where
  toFun x := (Function.update x.1 s x.2,x.1 s)
  invFun x := (Function.update x.1 s x.2,x.1 s)
  left_inv x := by simp
  right_inv x := by simp

theorem EntropySlots.prefix_resample (g : S.Tuple → ℝ) :
    (∑ b, S.prob b * g b) =
      ∑ b, S.prob b * ∑ j, slotWeights (S.I s) (S.x s) j * g (Function.update b s j) := by
  let w := fun i => slotWeights (S.I i) (S.x i)
  have hw : (∑ j, w s j) = 1 := by
    unfold w slotWeights
    rw [← Finset.sum_div,div_self ((S.mass_pos s).trans_le (S.mass_le s)).ne']
  let f := fun x : S.Tuple × S.J s => S.prob x.1 * (w s x.2 * g x.1)
  calc
    _ = ∑ x, f x := by
      simp only [Fintype.sum_prod_type,f,← Finset.mul_sum,← Finset.sum_mul,hw,one_mul]
    _ = ∑ x, f (S.prefix_swap s x) := (Equiv.sum_comp (S.prefix_swap s) f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∏ i, w i (Function.update b s j i)) * (w s (b s) * g (Function.update b s j)) =
        (∏ i, w i (b i)) * (w s j * g (Function.update b s j))
      rw [S.prefix_update s w b j,← Finset.mul_prod_erase Finset.univ (fun i => w i (b i))
        (Finset.mem_univ s)]
      ring

theorem EntropySlots.prefix_uniform (g : S.Tuple → ℝ) {δ : ℝ}
    (h : ∀ b : S.Tuple, (∑ j, slotWeights (S.I s) (S.x s) j * g (Function.update b s j)) ≤ δ) :
    (∑ b, S.prob b * g b) ≤ δ := by
  rw [S.prefix_resample s g]
  exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (S.law.2 b)).trans_eq
    (by rw [← Finset.sum_mul,S.law.1,one_mul])

end SarnakK.OrdinaryLaw
