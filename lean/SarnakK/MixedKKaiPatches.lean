module

public import SarnakK.MixedKKaiShell

/-!
# Lipschitz partitions on the arithmetic box
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Nil
open Filter NumberField PrimeTransfer OrdinaryLaw
open scoped Classical BigOperators


variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
local notation "R" => 𝓞 K
local notation "dK" => Module.finrank ℚ K
variable {N D L H B s k E j d : ℕ} {ι : Type} [Fintype ι]

/-- A partition on the window, with globally bounded Lipschitz weights. -/
structure Patches (e : Coordinates K) (N L B : ℕ) (c : ι → R) (w : ι → R → ℝ) : Prop where
  inside : ∀ i, c i ∈ centredBox e N
  total : ∀ x ∈ centredBox e N, ∑ i, w i x = 1
  nonneg : ∀ i x, 0 ≤ w i x
  unit : ∀ i x, w i x ≤ 1
  lip : ∀ i x y, |w i x - w i y| ≤ (B:ℝ)/N * ‖rawTime e x - rawTime e y‖
  near : ∀ i x, w i x ≠ 0 → ‖rawTime e x - rawTime e (c i)‖ ≤ 2*((N:ℝ)/L)

theorem normalize_lip {a b A B : ℝ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (h : 0 ≤ b) (h' : b ≤ B) :
    |a/A - b/B| ≤ |a-b| + |A-B| := by
  have hA := zero_lt_one.trans_le ha
  have hB := zero_lt_one.trans_le hb
  have he : a/A - b/B = ((a-b) + b/B*(B-A))/A := by field_simp; ring
  rw [he,abs_div,abs_of_pos hA]
  refine (div_le_self (abs_nonneg _) ha).trans ((abs_add_le ..).trans
    (add_le_add le_rfl ?_))
  rw [abs_mul,abs_of_nonneg (div_nonneg h hB.le),abs_sub_comm B]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hB).mpr h')

theorem cell_diameter (hH : 0 < H) {x y : R} (h : grid e H x = grid e H y) :
    ‖rawTime e x - rawTime e y‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  change ‖(e x i:ℝ)-(e y i:ℝ)‖ ≤ (H:ℝ)
  rw [← Int.cast_sub,Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le.mpr (same_cell e H hH h i).le

theorem centers (e : Coordinates K) (N : ℕ) (hH : 0 < H) :
    ∃ c : ↥(labels e N H) → R, (∀ i, c i ∈ centredBox e N) ∧
      ∀ x ∈ centredBox e N, ∃ i, ‖rawTime e x - rawTime e (c i)‖ ≤ H := by
  have he (i : ↥(labels e N H)) :
      ∃ a ∈ centredBox e N, ∀ x ∈ centredBox e N,
        grid e H x = i.val → ‖rawTime e x - rawTime e a‖ ≤ H := by
    by_cases h : ∃ x ∈ centredBox e N, grid e H x = i.val
    · obtain ⟨a,ha,he⟩ := h
      exact ⟨a,ha,fun _ _ hx => cell_diameter hH (hx.trans he.symm)⟩
    exact ⟨0,by simp [mem_centredBox],fun x hx h' => (h ⟨x,hx,h'⟩).elim⟩
  choose c hc hh using he
  exact ⟨c,hc,fun x hx => ⟨⟨_,grid_mem e N H hH hx⟩,hh _ x hx rfl⟩⟩

def cellTent (e : Coordinates K) (H : ℕ) (a x : R) :=
  max (2 - ‖rawTime e x - rawTime e a‖ / H) 0

theorem cellTent_lip (e : Coordinates K) (H : ℕ) (a x y : R) :
    |cellTent e H a x - cellTent e H a y| ≤
      ‖rawTime e x - rawTime e y‖ / H := by
  unfold cellTent
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (by
    simpa only [sub_sub_sub_cancel_right] using
      abs_norm_sub_norm_le (rawTime e x - rawTime e a) (rawTime e y - rawTime e a))
    (Nat.cast_nonneg _)

end SarnakK.PrimeClasses.Kai.Vaughan.Nil
