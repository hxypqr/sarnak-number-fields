module

public import SarnakK.RealizeKStepPoints

/-!
# Many large derivatives on integer overlaps

The first shift average of the cyclic Gowers power gives a dense set
of shifts with large lower-order power. Each such shift lifts to a
unique integer difference. The lower-order interval function vanishes
outside the true overlap of the two translated intervals.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Step

variable {N k : ℕ} {h : G N} {f : ℤ → ℝ} {δ : ℝ}

def delta (N : ℕ) (f : ℤ → ℝ) (i n : ℤ) : ℝ :=
  if n+i ∈ positiveInterval N then f (n+i) * f n else 0

theorem delta_bound (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1) (i : ℤ) :
    ∀ n ∈ positiveInterval N, |delta N f i n| ≤ 1 := by
  intro n hn
  rw [delta]
  split
  next hi =>
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _ hi)).trans (hf _ hn)
  simp

theorem delta_cyclic (f : ℤ → ℝ) (hh : valid h) :
    multiplicativeDiff (cyclic N f) h = cyclic N (delta N f (shift h)) := by
  funext x
  by_cases hx : inside x
  · obtain ⟨n,hn,rfl⟩ := hx
    rw [multiplicativeDiff,cyclic,cyclic,extendZero_apply (preserved N) _ hn,
      extendZero_apply (preserved N) _ hn,Complex.conj_ofReal,delta]
    split
    next hi =>
      have he : modMap N n + h = modMap N (n + shift h) := by
        rw [map_add,(shift_valid hh).2]
      rw [he,extendZero_apply (preserved N) _ hi,Complex.ofReal_mul]
    next hi =>
      have hh' : ¬ inside (modMap N n + h) := mt (inside_mod_add hn hh).mp hi
      simp [extendZero,show ¬ ∃ m ∈ positiveInterval N, modMap N m = modMap N n + h from hh']
  unfold inside at hx
  simp [multiplicativeDiff,cyclic,extendZero,hx]

theorem power_bound {X : Type} [AddCommGroup X] [Fintype X] {w : X → ℂ}
    (hw : ∀ x, ‖w x‖ ≤ 1) (k : ℕ) : gowersPower k w ≤ 1 :=
  (power_le_energy k hw).trans (Finset.expect_le Finset.univ_nonempty fun _ _ =>
    pow_le_one₀ (norm_nonneg _) (hw _))

theorem card_large {X : Type} [Fintype X] [Nonempty X] {v : X → ℝ}
    (hv : ∀ x, v x ≤ 1) (hd : 0 ≤ δ) (h : 2*δ ≤ 𝔼 x, v x) :
    δ * Fintype.card X ≤ ((Finset.univ.filter fun x => δ ≤ v x).card:ℝ) := by
  have he : (𝔼 x, v x) ≤
      𝔼 x : X, ((if δ ≤ v x then (1:ℝ) else 0) + δ) := by
    refine Finset.expect_le_expect fun x _ => ?_
    split
    · exact (hv _).trans (le_add_of_nonneg_right hd)
    next hx => rw [zero_add]; exact (lt_of_not_ge hx).le
  rw [Finset.expect_add_distrib,Fintype.expect_const] at he
  conv_rhs at he => rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole]
  exact (le_div_iff₀ (by positivity : 0 < (Fintype.card X:ℝ))).mp (by linarith)

variable [NeZero N]

theorem valid_of_large (hd : 0 < δ)
    (ha : δ ≤ gowersPower k (multiplicativeDiff (cyclic N f) h)) : valid h := by
  by_contra hh
  have hz (x : G N) : multiplicativeDiff (cyclic N f) h x = 0 := by
    by_contra hn
    apply hh
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    exact valid_of_overlap (x := x) (extendZero_support (show cyclic N f x ≠ 0 from fun he => hb (by rw [he,map_zero])))
      (extendZero_support ha)
  have hu := power_le_energy k (g := multiplicativeDiff (cyclic N f) h) (fun x => by simp [hz])
  simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),Fintype.expect_const] at hu
  exact hd.not_ge (ha.trans hu)

theorem many_shifts (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hd : 0 < δ) (hu : 2*δ ≤ gowersPower (k+1) (cyclic N f)) :
    ∃ H : Finset (G N), δ * Fintype.card (G N) ≤ (H.card:ℝ) ∧
      ∀ h ∈ H, valid h ∧ δ ≤ boxUniformity (positiveInterval N) (k+1) (delta N f (shift h)) := by
  rw [gowersPower] at hu
  have hb := fun h => power_bound (Derivative.diff_bound (cyclic_bound hf) h) k
  refine ⟨_,card_large hb hd.le hu,fun h hh => ?_⟩
  have hg := (Finset.mem_filter.mp hh).2
  have hv := valid_of_large hd hg
  refine ⟨hv,?_⟩
  have hδ := hg.trans (hb h)
  rw [delta_cyclic f hv] at hg
  exact le_of_pow_le_pow_left₀ (by positivity : (2^(k+1):ℕ) ≠ 0)
    (boxUniformity_nonneg _ (Nat.succ_pos _) _)
    ((pow_le_of_le_one hd.le hδ (by positivity : (2^(k+1):ℕ) ≠ 0)).trans
      (hg.trans (gowersPower_extendZero_le_boxUniformity (preserved N) k _)))

end SarnakK.Hecke.CoordinateInverse.Step
