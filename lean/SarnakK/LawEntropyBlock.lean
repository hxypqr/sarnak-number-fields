module

public import SarnakK.LawEntropyVolumes
public import SarnakK.PrefixBridgeModulus

/-!
# Prime labels, widths, and separation for an interval of slots

The same bounds apply to the initial and terminal intervals. A
single integral height controls all possible prefixes at the cut,
and every later prime norm exceeds its cube.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid.Chain
open NumberField Hecke Seed CellLaw EntropyScale
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} (B : Chain P G u)

theorem block_pairwise (a l : ℕ) :
    Pairwise (fun i j => IsCoprime ((B.block a l).ideals i) ((B.block a l).ideals j)) := by
  refine slots_pairwise _ fun s t h => B.disjoint ?_
  exact fun he => h (Fin.ext (Nat.add_left_cancel he))

theorem block_prime (a l : ℕ) (i : Labels (B.block a l).J (B.block a l).I) :
    ((B.block a l).ideals i).IsPrime := slots_prime _ i

theorem block_generated (a l : ℕ) (i : Labels (B.block a l).J (B.block a l).I) :
    ∃ x : 𝓞 K, Ideal.span {x} = (B.block a l).ideals i :=
  ⟨(B.slot (a+i.1.val)).generator i.2.1 i.2.2,rfl⟩

theorem block_norm (a l : ℕ) (i : Labels (B.block a l).J (B.block a l).I) :
    scale K (B.start a-1) ≤ (Ideal.absNorm ((B.block a l).ideals i) : ℝ) := by
  let Y := B.slot (a+i.1.val)
  have h : B.start a - 1 ≤ Y.start - 1 :=
    Nat.sub_le_sub_right (B.strict.monotone (Nat.le_add_right _ _)) _
  exact ((scale_strict K).monotone h).trans (((Y.x_bounds i.2.1).1).trans
    (Y.x_lower i.2.1 i.2.2))

theorem block_large (a l : ℕ) (i : Labels (B.block a l).J (B.block a l).I) :
    scale K (B.first/8) < (Ideal.absNorm ((B.block a l).ideals i) : ℝ) := by
  have h := B.five
  have h₁ := B.base_le a
  exact ((scale_strict K) (by omega : B.first/8 < B.start a-1)).trans_le (B.block_norm a l i)

include B in
theorem spread {l : ℕ} (hL : 10*l ≤ L) :
    (1 + 2/(L:ℝ))^l ≤ 3/2 := by
  have hl : 2 ≤ L := B.fine
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : 10 * (l:ℝ) ≤ L := by exact_mod_cast hL
  have he : (l:ℝ) * (2/(L:ℝ)) ≤ 1/5 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  calc
    _ ≤ (Real.exp (2/(L:ℝ)))^l :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2/(L:ℝ))]) l
    _ = Real.exp (l * (2/(L:ℝ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (1/5) := Real.exp_le_exp.mpr he
    _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)

theorem block_width (a l : ℕ) (hL : 10*l ≤ L) (b : (B.block a l).Tuple)
    (d : ∀ s, (B.block a l).I s (b s)) :
    (∏ s, (Ideal.absNorm ((B.block a l).p s (b s) (d s)) : ℝ)) ≤
      3/2 * (B.block a l).spanSize b := by
  refine (B.block a l).prefix_width b (fun _ => 1 + 2/(L:ℝ))
    (fun s i => (B.slot (a+s.val)).x_close (b s) i) ?_ d
  rw [Finset.prod_const,Finset.card_univ]
  exact (Fintype.card_fin l).symm ▸ B.spread hL

def height (j : ℕ) : ℕ := base K ^ (B.start (j * width u) / 4)

theorem height_lower (j : ℕ) : scale K (B.first/4) ≤ B.height j :=
  (scale_strict K).monotone (Nat.div_le_div_right (B.base_le _))

theorem height_upper {W : ℝ} (hW : W ≤ scale K (B.first/8))
    (j : ℕ) (b : (B.block 0 (j * width u)).Tuple) :
    W * (B.block 0 (j * width u)).spanSize b ≤ B.height j := by
  refine le_trans (mul_le_mul_of_nonneg_right hW ((B.block _ _).spanSize_pos b).le) ?_
  have h := B.area 0 (j*width u) b
  rw [Nat.zero_add,start] at h
  exact h.trans ((scale_strict K).monotone (by omega : B.start (j*width u)/8 ≤
    B.start (j*width u)/4))

theorem height_cut (j l : ℕ)
    (i : Labels (B.block (j*width u) l).J (B.block (j*width u) l).I) :
    (B.height j : ℝ)^3 < (Ideal.absNorm ((B.block (j*width u) l).ideals i) : ℝ) := by
  refine lt_of_lt_of_le ?_ (B.block_norm _ _ i)
  rw [height,← Nat.cast_pow,← pow_mul]
  have h := B.five.trans (B.base_le (j*width u))
  exact (scale_strict K) (by omega : B.start (j*width u)/4 * 3 < B.start (j*width u)-1)

end SarnakK.OrdinaryLaw.EntropyGrid.Chain
