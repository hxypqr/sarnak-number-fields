module

public import SarnakK.PlaneKFlat

/-!
# Uniform bounds in the scaled chart y log(n/z) on the selected windows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

open Filter MarkGraph

variable {L X H β c Y B : ℝ} {e : Coordinates K} {k : ℕ}
    {ι : Type} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)}

def scaledLog (Y : ℝ) (z n : 𝓞 K) : J → ℝ := Y • logCoord (atCentre z n)

theorem scaledLog_lip (hL : 0 < L) (hX : 0 < X) (hH : 0 < H) (hy : 0 ≤ Y)
    (hY : Y ≤ X/H) {z n m : 𝓞 K} (hz : z ∈ annulus K L X)
    (hn : n ≠ 0 ∧ ‖(atCentre z n).val-1‖ ≤ 1/2)
    (hm : m ≠ 0 ∧ ‖(atCentre z m).val-1‖ ≤ 1/2) :
    ‖scaledLog Y z n - scaledLog Y z m‖ ≤ (2*L/H) * ‖arch K n - arch K m‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro j
  simp only [scaledLog,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← mul_sub,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hy]
  refine (mul_le_mul hY (logCoord_diff hn.2 hm.2 j) (abs_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (centre_diff hL hX hz hn.1 hm.1) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  field_simp

structure LogBox (z : 𝓞 K) (S : Set (𝓞 K)) (Y H L B : ℝ) : Prop where
  small : ∀ n ∈ S, ‖scaledLog Y z n‖ ≤ B
  lip : ∀ n ∈ S, ∀ m ∈ S,
    ‖scaledLog Y z n - scaledLog Y z m‖ ≤ (2*L/H) * ‖arch K n - arch K m‖

theorem log_boxes (e : Coordinates K) {L β : ℝ} (hL : 1 < L) (hβ : 0 < β) (B' j : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {a b i u h : ℕ}, MarkedWindow a b B' j i u h X →
      ∀ {ι : Type} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {c : ℝ} {k : ℕ},
        CutWindows e x I L X h β c k →
      ∀ {Y : ℝ}, 0 ≤ Y → Y ≤ X/h → ∀ i, LogBox (x i) (I i) Y h L A := by
  obtain ⟨M,hM,h⟩ := centred_embedding_cap e
  obtain ⟨δ,hδ,_,hc⟩ := centre_ball e hL hβ
  have hl := zero_lt_one.trans hL
  refine ⟨max 1 (2*L*M*β),le_max_left _ _,?_⟩
  filter_upwards [log_room δ⁻¹ j,eventually_gt_atTop (0:ℝ)] with X hr hx
  intro a b i u h' w ι x I c k hw Y hy hY i'
  have hh : 0 < (h':ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  have hs : (h':ℝ) ≤ δ * X := (inv_mul_le_iff₀ hδ).mp
    ((le_div_iff₀ hh).mp (hr _ hh w.side_upper))
  have hz := hw.centre i'
  have hn := fun n (hmem : n ∈ I i') => hc hx hh hs _ hz n (hw.sites i' n hmem)
  refine ⟨?_,fun n h₁ m h₂ => scaledLog_lip hl hx hh hy hY hz (hn _ h₁) (hn _ h₂)⟩
  intro n hmem
  have h₀ : (x i') ≠ 0 ∧ ‖(atCentre (x i') (x i')).val-1‖ ≤ 1/2 :=
    ⟨band_point_ne hl hx hz,by simp [atCentre]⟩
  have he := scaledLog_lip hl hx hh hy hY hz (hn n hmem) h₀
  have hzero : scaledLog Y (x i') (x i') = 0 := by
    funext j
    simp [scaledLog,atCentre,logCoord_one]
  rw [hzero,sub_zero] at he
  have hdiff : ‖arch K n - arch K (x i')‖ ≤ M*(β*h') := by
    apply arch_upper (by positivity)
    intro φ
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,← map_sub,← map_sub]
    exact h _ (by positivity) _ (hw.sites i' n hmem) φ
  refine he.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans ?_)
  refine le_trans ?_ (le_max_right _ _)
  exact le_of_eq (by field_simp)

end SarnakK.PrimeTransfer.ArchPeriod
