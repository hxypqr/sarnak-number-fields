module

public import SarnakK.MarkWaveSection

/-!
# Products of compact gauges

The product cost is a maximum. The cost and the speed of the
average observable are independent of the number of factors.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X Y : PolynomialSpace e} {u n : ℕ}

namespace CompactGauge

def product (a : CompactGauge X u) (b : CompactGauge Y u) :
    CompactGauge (X.product Y) u where
  size x := max (a.size x.1) (b.size x.2)
  nonneg x := (a.nonneg _).trans (le_max_left _ _)
  lift := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨l,hl,hl'⟩ := a.lift (QuotientGroup.mk g.1)
    obtain ⟨r,hr,hr'⟩ := b.lift (QuotientGroup.mk g.2)
    refine ⟨(l,r),QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp hl,QuotientGroup.eq.mp hr⟩,?_⟩
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    rintro (i|j)
    · exact (norm_le_pi_norm (X.coord l) i).trans hl'
    exact (norm_le_pi_norm (Y.coord r) j).trans hr'
  small := by
    intro x y hx hy
    let f := (X.product Y).coord
    have left (z) : ‖X.coord z.1‖ ≤ ‖f z‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact norm_le_pi_norm (f z) (.inl i)
    have right (z) : ‖Y.coord z.2‖ ≤ ‖f z‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact norm_le_pi_norm (f z) (.inr i)
    apply max_le
    · refine (a.small _ _ ((left x).trans hx) ((left y).trans hy)).trans
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact norm_le_pi_norm (f x - f y) (.inl i)
    refine (b.small _ _ ((right x).trans hx) ((right y).trans hy)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact norm_le_pi_norm (f x - f y) (.inr i)

end CompactGauge

namespace SignalGauge

variable {Z : GroupPath e}

def phase (a : SignalGauge Z.toGroupSignal u) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    SignalGauge (Z.phase z hz).toGroupSignal u where
  toCompactGauge := a.toCompactGauge
  speed x y := by
    change ‖z*Z.read (QuotientGroup.mk x) - z*Z.read (QuotientGroup.mk y)‖ ≤ _
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (a.speed x y)

def constant (e : Coordinates K) (u : ℕ) :
    SignalGauge (GroupPath.constant e).toGroupSignal u where
  size _ := 0
  nonneg _ := le_rfl
  lift x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g,rfl,?_⟩
    change ‖(0 : Space 0)‖ ≤ 1
    exact norm_zero.trans_le zero_le_one
  small _ _ _ _ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  speed _ _ := by change ‖(1:ℂ)-1‖ ≤ 2*0; simp

variable {V : Fin n → GroupPath e}

def tuple (a : ∀ i, SignalGauge (V i).toGroupSignal u) (hn : 0 < n) :
    SignalGauge (GroupPath.tuple V hn).toGroupSignal u where
  size g := ⨆ i, (a i).size (g i)
  nonneg g := (a ⟨0,hn⟩).nonneg _ |>.trans (le_ciSup (f := fun i => (a i).size (g i))
    (Set.finite_range _).bddAbove ⟨0,hn⟩)
  lift := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    choose y hy hy' using fun i => (a i).lift (QuotientGroup.mk (g i))
    refine ⟨y,QuotientGroup.eq.mpr (fun i _ => QuotientGroup.eq.mp (hy i)),?_⟩
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    exact fun j => (norm_le_pi_norm ((V j.1).space.coord (y j.1)) j.2).trans (hy' _)
  small := by
    intro x y hx hy
    let f := (GroupPath.tuple V hn).space.coord
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    apply ciSup_le
    intro i
    have h (z) : ‖(V i).space.coord (z i)‖ ≤ ‖f z‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      exact fun j => norm_le_pi_norm (f z) ⟨i,j⟩
    refine ((a i).small (x i) (y i) ((h x).trans hx) ((h y).trans hy)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun j => norm_le_pi_norm (f x-f y) ⟨i,j⟩
  speed := by
    intro x y
    change ‖(n:ℝ)⁻¹ • (∑ i, (V i).read (x i)) - (n:ℝ)⁻¹ • (∑ i, (V i).read (y i))‖ ≤ _
    rw [← smul_sub,← Finset.sum_sub_distrib]
    apply Witness.mean_bound hn
    intro i
    exact ((a i).speed (x i) (y i)).trans (mul_le_mul_of_nonneg_left
      (le_ciSup (f := fun j => (a j).size (x j*(y j)⁻¹)) (Set.finite_range _).bddAbove i)
      (by norm_num))

end SignalGauge
end SarnakK.PrimeTransfer.MarkWave
