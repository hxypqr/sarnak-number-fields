module

public import SarnakK.MarkWaveNormalize
public import SarnakK.MarkWaveLower

/-!
# Uniform exceptional density for a fixed test

The error uses the true number of points on a progression. Combining
the lower row count with the smoothing inequality gives a bound for
the density under uniform residues, as in the lifting argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke Filter
open scoped Classical BigOperators

variable {V D : Type} [Fintype V] {R : D → Type} {q : ∀ d, V → R d}
    {f : V → ℝ} {b ε : ℝ}

def centered (f : V → ℝ) (x : V) := f x - 𝔼 y, f y

theorem sum_centered [Nonempty V] (f : V → ℝ) : ∑ x, centered f x = 0 := by
  unfold centered
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),
    sub_self]

theorem centered_bound [Nonempty V] (hf : ∀ x, |f x| ≤ b) (x : V) : |centered f x| ≤ 2*b := by
  have h : |𝔼 y, f y| ≤ b := abs_le.mpr
    ⟨Finset.le_expect Finset.univ_nonempty (fun y _ => (abs_le.mp (hf y)).1),
      Finset.expect_le Finset.univ_nonempty (fun y _ => (abs_le.mp (hf y)).2)⟩
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) h)

def bad (q : ∀ d, V → R d) (f : V → ℝ) (ε : ℝ) (d : D) (r : R d) :=
  ε * size q d r < |∑ x : Slice q d r, centered f x.val|

theorem good_row (d : D) (r : R d) (h : ¬ bad q f ε d r) :
    |(∑ x : Slice q d r, f x.val) - fraction q d r * ∑ x, f x| ≤ ε * size q d r := by
  unfold bad centered at h
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.expect_eq_sum_div_card,← mul_div_assoc,mul_div_right_comm] at h
  exact le_of_not_gt h

variable [Fintype D] [∀ d, Fintype (R d)]

theorem density_bad {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hl : ∀ d r, (Fintype.card V:ℝ) ≤ a * (Fintype.card (R d) * size q d r)) :
    ε * density ρ (bad q f ε) * Fintype.card V ≤
      a * (ρ * ∑ d, ∑ r, |∑ x : Slice q d r, centered f x.val|) := by
  unfold density
  rw [mul_left_comm ε, mul_assoc ρ, mul_left_comm a]
  apply mul_le_mul_of_nonneg_left _ hρ
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r _ => ?_
  split
  next h =>
    have : Nonempty (R d) := ⟨r⟩
    have hr : 0 < (Fintype.card (R d):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_lt h) ha)
    rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left (hl d r) he).trans_eq (by ring)
  next => rw [mul_zero,zero_mul]; exact mul_nonneg ha (abs_nonneg _)

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem fixed_rows (e : Coordinates K) (A : BallSupply K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i : ℕ in atTop,
      ∀ {ξ c : ℝ} {P : Finset (𝓞 K)} [∀ d, Fintype (PrimeAlphabet P d)], A.Cell i ξ c P →
      ∀ {N : ℕ}, 2^i*(i+1)^7 ≤ N → ∀ {f : ↥(cube e N) → ℝ}
      {b ε : ℝ}, 0 ≤ b → (∀ x, |f x| ≤ b) → 0 ≤ ε →
      ε * density (ratio K i) (bad (cubeClasses e P N) f ε) ≤ C * b / ((i:ℝ)+1)^2 := by
  obtain ⟨C,hC,h⟩ := fixed_test e A
  refine ⟨8^dK*C*2,by positivity,?_⟩
  filter_upwards [h,lower_rows e] with i hi hl
  intro ξ c P _ H N hN f b ε hb hf he
  have hn : 0 < N := (by positivity : 0 < 2^i*(i+1)^7).trans_le hN
  have : Nonempty ↥(cube e N) := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe,card_cube]; positivity)
  have h₁ := hi H hN (sum_centered f) (by positivity) (centered_bound hf)
  have h₂ := density_bad (f := f) (ratio_pos (K := K) i).le (by positivity) he (hl H hN)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Fintype.card_pos (α := ↥(cube e N))) : (0:ℝ) < _)
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 8^dK)).trans_eq (by ring))

end SarnakK.PrimeTransfer.MarkWave
