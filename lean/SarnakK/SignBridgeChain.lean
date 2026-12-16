module

public import SarnakK.SignBridgeStep

/-!
# A single candidate for the entire harmonic descent

The energy budget may depend on the original tolerance. It is fixed
before the number of steps or the precision of the row approximations.
The active set used during the descent may depend on the chosen band.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {Ω P Q S T F : Finset (𝓞 K)}

def volume (T S : Finset (𝓞 K)) : ℝ :=
  ∑ n ∈ S, markAt T n / OrdinaryLaw.mass n

theorem volume_mono (T : Finset (𝓞 K)) (h : F ⊆ S) : volume T F ≤ volume T S :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    div_nonneg (markAt_nonneg _ _) (Nat.cast_nonneg _))

theorem vector_energy (T : Finset (𝓞 K)) (h : S ⊆ Ω) :
    ‖vector Ω T S‖^2 ≤ volume T S := by
  rw [vector,(signed_inWindow h).norm_weighted]
  unfold testCross volume
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [signed,hn])]
  refine Finset.sum_le_sum fun n hn => ?_
  change _ / OrdinaryLaw.mass n ≤ _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [signed,ite_eq_left hn,Pi.mul_apply,top,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  have hn' : (weight .liouville n)^2 ≤ 1 := by
    simpa only [one_pow] using sq_le_sq.mpr
      ((abs_weight_le_one .liouville n).trans_eq abs_one.symm)
  rw [mul_left_comm,← sq]
  exact mul_le_of_le_one_right (markAt_nonneg _ _) hn'

structure Budget (M δ ε : ℝ) (m : ℕ) : Prop where
  energy : 0 < M
  tolerance : 0 < δ
  precision : 0 < ε
  length : M < (m : ℝ) * decrement δ M
  small : ε ≤ δ / 4
  cost : 8 * ε ≤ decrement δ M
  loss : 8 * (m : ℝ) * ε ≤ δ

theorem budget_exists {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ m ε, Budget M δ ε m := by
  have hg : 0 < decrement δ M := by unfold decrement; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (M / decrement δ M)
  let ε := min (δ / (8 * ((m : ℝ) + 1))) (decrement δ M / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h := (le_div_iff₀ (by positivity : 0 < 8 * ((m : ℝ) + 1))).mp
    (show ε ≤ δ / (8 * ((m : ℝ) + 1)) from min_le_left _ _)
  refine ⟨m,ε,hM,hδ,hε,(div_lt_iff₀ hg).mp hm,?_,?_,?_⟩
  · linarith only [h,hε,mul_nonneg (Nat.cast_nonneg m) hε.le]
  · linarith only [show ε ≤ decrement δ M / 8 from min_le_right _ _]
  · linarith only [h,hε]

def Chain (Ω T F : Finset (𝓞 K)) (A : Test) (long : ℝ → Prop)
    (M δ ε c : ℝ) (m : ℕ) (U : Fin 4 → Set (Space Ω)) : Prop :=
  ∃ P Q S, Layers Ω P Q T F S ∧ volume T S ≤ M ∧
    ∃ C : ℕ → Test → Prop, C 0 A ∧
      (∀ n ≤ m, ∀ a, C n a → ∀ x ∉ F, a x = 0) ∧
      ∀ n < m, ∀ a, C n a → δ/2 ≤ (pairing Ω (top T) a).re →
        Nonempty (Step Ω P Q T F S a (C (n+1)) long ε c U)

variable {A : 𝓞 K → ℂ} {long : ℝ → Prop} {M δ ε c : ℝ} {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem Chain.bound {U : Fin 4 → Set (Space Ω)} (h : Chain Ω T F A long M δ ε c m U)
    (hb : Budget M δ ε m) (ha : InWindow Ω A) (ha' : testEnergy A ≤ M)
    (hl : ∀ v, long v → |v| ≤ ε)
    (hg : ∀ t, ∀ x, WaveCost (U t) c x → |inner ℝ (vector Ω T F) x| ≤ ε/2) :
    (pairing Ω (top T) A).re < 3 * δ / 4 := by
  obtain ⟨P,Q,S,l,hv,C,hc,hs,hu⟩ := h
  have hzero (n : ℕ) (hn : n ≤ m) (a : Test) (ht : C n a) (x : 𝓞 K) (hx : x ∉ S) :
      a x = 0 := hs n hn a ht x (mt (@l.active x) hx)
  have he : ‖project Ω A‖^2 ≤ M := ha.norm.trans_le ha'
  have hx := (vector_energy T l.window).trans hv
  have h₀ : embedded Ω (C 0) (project Ω A) := ⟨_,hc,rfl⟩
  rw [← score_eq T l.window (hzero 0 (Nat.zero_le m) A hc)]
  refine finite_bound («Test» := fun n => embedded Ω (C n))
    (U := (band Ω P l.left l.p).lower) (V := (band Ω Q l.right l.q).lower)
    (N := (band Ω P l.left l.p).energyVector) hb.energy hx hb.tolerance hb.precision
    hb.length hb.small hb.cost hb.loss he h₀ ?_
  rintro n hn _ ⟨a,ht,rfl⟩ hs'
  rw [score_eq T l.window (hzero n hn.le a ht)] at hs'
  obtain ⟨row⟩ := hu n hn a ht hs'
  obtain ⟨step⟩ := row.toConditional l hb.precision hg
  exact step.toUpper hl

theorem selected_bound {α : Type} [Fintype α] {U : Fin 4 → α → Set (Space Ω)}
    (hb : Budget M δ ε m) (hc : 0 < c) (ha : InWindow Ω A) (ha' : testEnergy A ≤ M)
    (hl : ∀ v, long v → |v| ≤ ε)
    (hg : GramBounds Finset.univ U (vector Ω T F) ((ε/2)/c))
    (hs : ∀ i, Chain Ω T F A long M δ ε c m (fun t => U t i)) :
    (pairing Ω (top T) A).re < 3 * δ / 4 := by
  obtain ⟨i,_,hi⟩ := hg.select_cost hc hb.precision
  exact (hs i).bound hb ha ha' hl hi

end SarnakK.WeightedDescent.Harmonic
