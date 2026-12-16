module

public import SarnakK.DetectKLineLift

/-! # Simultaneous approximation for a normalized real row -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


def cell (ht : 0 < T) (u : ℝ) : Fin T :=
  ⟨⌊(T:ℝ)*Int.fract u⌋₊,by
    rw [Nat.floor_lt (by positivity)]
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩

theorem cell_close (ht : 0 < T) {u v : ℝ} (he : cell ht u = cell ht v) :
    Near (u-v) (1/(T:ℝ)) := by
  have h₁ := Nat.floor_le (show 0 ≤ (T:ℝ)*Int.fract u by positivity)
  have h₂ := Nat.lt_floor_add_one ((T:ℝ)*Int.fract u)
  have h₃ := Nat.floor_le (show 0 ≤ (T:ℝ)*Int.fract v by positivity)
  have h₄ := Nat.lt_floor_add_one ((T:ℝ)*Int.fract v)
  have h := congrArg Fin.val he
  simp only [cell] at h
  rw [h] at h₁ h₂
  refine ⟨⌊u⌋-⌊v⌋,?_⟩
  rw [Int.cast_sub,show u-v-((⌊u⌋:ℝ)-⌊v⌋) = Int.fract u - Int.fract v by unfold Int.fract; ring,
    le_div_iff₀ (by positivity),← abs_of_pos (show (0:ℝ) < T by positivity)]
  rw [← abs_mul,abs_le]
  constructor <;> linarith

theorem simultaneous (ht : 0 < T) (ζ : I → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ T^(Fintype.card I) ∧ ∀ i, Near (q*ζ i) (1/T) := by
  let d := Fintype.card I
  let f := fun n : Fin (T^d+1) => fun i : I => cell ht (n.val*ζ i)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _)
  wlog h : j < i generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) hij)
  refine ⟨i.val-j.val,Nat.sub_pos_of_lt h,by change i.val-j.val ≤ T^d; omega,?_⟩
  intro a
  rw [Nat.cast_sub (show j.val ≤ i.val from h.le),sub_mul]
  exact cell_close ht (congrFun he a)

theorem approximate_row (ht : 2 ≤ T) (hr : Fintype.card I ≤ r)
    (hz : ∀ i, |ζ i| ≤ 1) (hi : ∃ i, |ζ i| = 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ T^r ∧ ∃ k : I → ℤ, k ≠ 0 ∧ Short.size (2*T^r) k ∧
      ∀ i, |q*ζ i-k i| ≤ 1/(T:ℝ) := by
  have hp : 0 < T := by omega
  obtain ⟨q,hq,hq',hg⟩ := simultaneous hp ζ
  have hu := hq'.trans (Nat.pow_le_pow_right hp hr)
  unfold Near at hg
  choose k hk using hg
  have h₁ : 1/(T:ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast ht)
  refine ⟨q,hq,hu,k,?_,?_,hk⟩
  · intro h
    obtain ⟨i,hi⟩ := hi
    specialize hk i
    rw [h,Pi.zero_apply,Int.cast_zero,sub_zero,abs_mul,hi,mul_one,
      abs_of_nonneg (Nat.cast_nonneg _)] at hk
    exact (not_lt_of_ge (show (1:ℝ) ≤ q by exact_mod_cast hq)) (hk.trans_lt h₁)
  intro i
  have h : |(k i:ℝ)| ≤ 2*(q:ℝ) := by
    have hb : (1:ℝ) ≤ q := by exact_mod_cast hq
    have ha := abs_abs_sub_abs_le_abs_sub (q*ζ i) (k i:ℝ)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at ha
    linarith [(abs_le.mp (ha.trans (hk i))).1,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) q) (hz i)]
  have h' : |k i| ≤ (2*q:ℕ) := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at h'
  exact (show (k i).natAbs ≤ 2*q by exact_mod_cast h').trans (Nat.mul_le_mul_left _ hu)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
