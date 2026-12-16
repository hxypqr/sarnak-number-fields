module

public import SarnakK.PhaseGraph

/-!
# A common denominator for the coefficients in one central row

The denominator is a multiple of a prescribed integer. This keeps the
frequency in the high range also when all rounded angular indices vanish.
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def bucket (H : ℕ) (h : 0 < H) (x : ℝ) : Fin H :=
  ⟨⌊(H:ℝ)*Int.fract x⌋₊, Nat.floor_lt (by positivity) |>.mpr
    (by simpa using (mul_lt_mul_of_pos_left (Int.fract_lt_one x)
        (Nat.cast_pos.mpr h : 0 < (H:ℝ))))⟩

private theorem bucket_close {H : ℕ} (h : 0 < H) {x y : ℝ}
    (he : bucket H h x = bucket H h y) :
    |Int.fract x - Int.fract y| ≤ 1/(H:ℝ) := by
  have hh : 0 < (H:ℝ) := by positivity
  have eq : ⌊(H:ℝ)*Int.fract x⌋₊ = ⌊(H:ℝ)*Int.fract y⌋₊ := congrArg Fin.val he
  have hx := Nat.floor_le (mul_nonneg hh.le (Int.fract_nonneg x))
  have hx' := Nat.lt_floor_add_one ((H:ℝ)*Int.fract x)
  rw [eq] at hx hx'
  have hy := Nat.floor_le (mul_nonneg hh.le (Int.fract_nonneg y))
  have hy' := Nat.lt_floor_add_one ((H:ℝ)*Int.fract y)
  rw [le_div_iff₀ hh, ← abs_of_pos hh, ← abs_mul, abs_le]
  constructor <;> linarith only [hx,hx',hy,hy']

theorem approximate (b : κ → ℝ) (m H : ℕ) (h : 0 < H) :
    ∃ n : ℕ, m ≤ n ∧ n ≤ m*H^Fintype.card κ ∧
      ∃ k : κ → ℤ, ∀ i, |n*b i - (k i:ℝ)| ≤ 1/(H:ℝ) := by
  let N := H^Fintype.card κ
  let t (j : Fin (N+1)) (i : κ) : ℝ := (m:ℝ)*j.val*b i
  let f (j : Fin (N+1)) (i : κ) := bucket H h (t j i)
  have hne : ¬ Function.Injective f := by
    intro hf
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self N hcard
  obtain ⟨u,v,he,huv⟩ := Function.not_injective_iff.mp hne
  have pick : ∃ x y : Fin (N+1), y.val < x.val ∧ f x = f y := by
    rcases lt_or_gt_of_ne huv with h'|h'
    · exact ⟨v,u,h',he.symm⟩
    exact ⟨u,v,h',he⟩
  obtain ⟨x,y,hxy,hf⟩ := pick
  refine ⟨m*(x.val-y.val),Nat.le_mul_of_pos_right _ (by omega),
    Nat.mul_le_mul_left _ (show x.val-y.val ≤ N by omega),
    fun i => ⌊t x i⌋ - ⌊t y i⌋,fun i => ?_⟩
  have hb := bucket_close h (congrFun hf i)
  rw [Nat.cast_mul,Nat.cast_sub hxy.le,Int.cast_sub]
  apply le_trans _ hb
  apply le_of_eq
  congr 1
  unfold Int.fract t
  ring

end SarnakK.MixedCentral
