module

public import SarnakK.RowSignLinear

/-!
# Changing the target basis in the number-field linear-forms estimate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K E I J : Type} [Field K] [NumberField K] [AddCommGroup E] [Module (𝓞 K) E]
  [Fintype I]
local notation "dK" => Module.finrank ℚ K

/-- A fixed change of integral basis costs one constant, independently
of the number of variables and the affine system. -/
theorem basis_height (e f : Coordinates K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : 𝓞 K, ∀ H : ℝ, 0 ≤ H →
      (∀ i, |(f x i : ℝ)| ≤ H) → ∀ i, |(e x i : ℝ)| ≤ C * H := by
  let g := f.symm.trans e
  let B (i j : Fin dK) : ℝ := |(g (Pi.single j 1) i : ℝ)|
  have hB (i j) : 0 ≤ B i j := abs_nonneg _
  refine ⟨1 + ∑ i, ∑ j, B i j, le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j), ?_⟩
  intro x H hH hx i
  have hx' : ∑ j : Fin dK, f x j • (Pi.single j 1 : Fin dK → ℤ) = f x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have he : e x = g (∑ j : Fin dK, f x j • (Pi.single j 1 : Fin dK → ℤ)) := by
    rw [hx']
    exact (congrArg e (f.symm_apply_apply x)).symm
  rw [he,map_sum,Finset.sum_apply,Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin dK, B i j * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [map_zsmul,Pi.smul_apply,smul_eq_mul,Int.cast_mul,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hx j) (hB i j)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hH
      exact (Finset.single_le_sum (f := fun l => ∑ j, B l j)
        (fun l _ => Finset.sum_nonneg fun j _ => hB l j)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

/-- An extra power of the logarithm absorbs the basis-change cost.
The density data, kernel indices and variable domain remain unchanged. -/
theorem KaiLinear.changeBasis {e : Coordinates K} (h : KaiLinear e)
    (e' : Coordinates K) : KaiLinear e' := by
  obtain ⟨M,hM,hm⟩ := basis_height e e'
  intro A hA d t
  obtain ⟨C,hC,h'⟩ := h (A+1) (by omega) d t
  refine ⟨C,hC,?_⟩
  have hl : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h',hl.eventually (eventually_ge_atTop M),eventually_gt_atTop 0]
    with N hN hlog hn
  intro E _ _ I J _ f hi hd s hs ht b L hH hL β hβ Ω hc hΩ hy D hD
  have h₁ := hM.trans hlog
  have h₀ := zero_le_one.trans h₁
  have hp : 0 < (N:ℝ) := by positivity
  refine (hN E I J f hi hd s hs ht b L ?_ hL β hβ Ω hc hΩ hy D hD).trans ?_
  · intro j hj
    obtain ⟨hb,hb'⟩ := hH j hj
    rw [pow_succ']
    constructor
    · intro i
      rw [div_le_iff₀ hp,mul_assoc]
      exact (hm _ _ (mul_nonneg (pow_nonneg h₀ _) hp.le)
        (fun l => (div_le_iff₀ hp).mp (hb l)) i).trans
        (mul_le_mul_of_nonneg_right hlog (by positivity))
    intro i k
    exact (hm _ _ (pow_nonneg h₀ _) (hb' i) k).trans
      (mul_le_mul_of_nonneg_right hlog (pow_nonneg h₀ _))
  · exact div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_right₀ h₁ (Nat.le_succ _))

end SarnakK.PrimeClasses
