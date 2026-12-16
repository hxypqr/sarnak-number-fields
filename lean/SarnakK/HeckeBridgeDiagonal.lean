module

public import SarnakK.HeckeBridgeSchedule

/-!
# Choosing the number of jumps after the fixed-complexity estimates

All per-stage thresholds and the terminal threshold can depend on the
stage. For each fixed stage count, choose the first side, both final
mark bands and the required radius. Then let the stage count increase
along the samples. The last dyadic mark remains subpower.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- A selection can be made on the original sequence, with no subsequence. -/
theorem choose_slow (P : ℕ → ℕ → Prop) (h : ∀ m, ∀ᶠ i in atTop, P m i) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ i in atTop, P (m i) i := by
  let m (i : ℕ) := Nat.findGreatest (fun k => P k i) i
  refine ⟨m,tendsto_atTop.2 fun n => ?_,?_⟩
  · filter_upwards [h n,eventually_ge_atTop n] with i hi hn
    exact Nat.le_findGreatest hn hi
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le i) hi

variable {H : ℕ → ℕ} {X : ℕ → ℝ}

theorem jump_fixed (K : Type) [Field K] [NumberField K]
    (p : ℕ → JumpLimits) (N : ℕ → ℕ) (D B m T : ℕ) (U : ℕ → ℕ → ℝ)
    (hH : Tendsto H atTop atTop) (hX : Tendsto X atTop atTop) :
    ∃ t : ℕ, T ≤ t ∧ m ≤ t ∧ ∀ᶠ i in atTop,
      (((2^(B*t) : ℕ) : ℝ)^m ≤ X i) ∧
      ∃ (h ℓ : ℕ → ℕ) (Y : ℝ), JumpSchedule K p N D m t (H i) (X i) h ℓ Y ∧
        gridRadius K (D*t) ≤ Y ∧ U t (h m) ≤ Y := by
  let C := (Finset.range m).sup (fun k => max (N k) ((p k).width*5))
  let a := C+4+D^7+T+m
  let t := jumpGap a m
  have ht : a ≤ t := jumpGap_ge a m
  have ha : 4 ≤ a := by unfold a; omega
  have hd : D^7 ≤ t := by unfold a at ht; omega
  have hq (k : ℕ) (hk : k < m) :
      N k ≤ jumpGap a k ∧ (p k).width*5 ≤ 2^(jumpIndex a k) := by
    have hc : max (N k) ((p k).width*5) ≤ C :=
      Finset.le_sup (f := fun j => max (N j) ((p j).width*5)) (Finset.mem_range.mpr hk)
    have hca : C ≤ a := by unfold a; omega
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hc.trans hca)
    exact ⟨h₁.trans (jumpGap_ge a k),(h₂.trans (jumpIndex_le a k)).trans Nat.lt_two_pow_self.le⟩
  let R := max (gridRadius K t) (max (gridRadius K (D*t)) (U t (jumpSide a m)))
  let b : ℝ := jumpSide a 0
  have hb : 0 < b := by unfold b jumpSide; positivity
  refine ⟨t,by unfold a at ht; omega,by unfold a at ht; omega,?_⟩
  filter_upwards [hH.eventually (eventually_ge_atTop (jumpSide a 0)),
    hX.eventually (eventually_ge_atTop (R*b)),
    hX.eventually (eventually_ge_atTop (((2^(B*t) : ℕ) : ℝ)^m))] with i hi hi' hu
  have hr := (le_div_iff₀ hb).mpr hi'
  obtain ⟨hy,hz⟩ := max_le_iff.mp hr
  obtain ⟨hy',hu'⟩ := max_le_iff.mp hz
  exact ⟨hu,jumpSide a,jumpGap a,X i / b,
    jumpSchedule_of_bounds ha hd hq hi (mul_div_cancel₀ _ hb.ne') hy,hy',hu'⟩

theorem jump_selection (K : Type) [Field K] [NumberField K]
    (p : ℕ → JumpLimits) (N : ℕ → ℕ) (D B : ℕ) (T : ℕ → ℕ) (U : ℕ → ℕ → ℕ → ℝ)
    (hH : Tendsto H atTop atTop) (hX : Tendsto X atTop atTop) :
    ∃ (m t : ℕ → ℕ), Tendsto m atTop atTop ∧ Tendsto t atTop atTop ∧
      Subpower (fun i => 2^(B*t i)) X ∧
      ∀ᶠ i in atTop, T (m i) ≤ t i ∧
      ∃ (h ℓ : ℕ → ℕ) (Y : ℝ), JumpSchedule K p N D (m i) (t i) (H i) (X i) h ℓ Y ∧
        gridRadius K (D*t i) ≤ Y ∧ U (m i) (t i) (h (m i)) ≤ Y := by
  choose t ht hmt h using fun m => jump_fixed K p N D B m (T m) (U m) hH hX
  obtain ⟨m,hm,hj⟩ := choose_slow _ h
  refine ⟨m,fun i => t (m i),hm,tendsto_atTop_mono (fun i => hmt (m i)) hm,?_,?_⟩
  · intro k
    filter_upwards [hm.eventually (eventually_ge_atTop k),hj] with i hi hi'
    have h₁ : 1 ≤ ((2^(B*t (m i)) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (2 : ℕ)^(B*t (m i)) from one_le_pow₀ (by decide))
    exact (pow_le_pow_right₀ h₁ hi).trans hi'.1
  filter_upwards [hj] with i hi
  exact ⟨ht (m i),hi.2⟩

end SarnakK.Hecke
