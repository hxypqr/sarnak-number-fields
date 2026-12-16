module

public import SarnakK.PlaneKRecenter

/-!
# Uniform logarithmic charts at the graph centres and transfer to the actual windows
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

theorem shifted_windows (e : Coordinates K) {L β : ℝ} (hL : 1 < L) (hβ : 0 < β)
    (B j : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {a b i u h : ℕ}, MarkedWindow a b B j i u h X →
      ∀ {ι : Type} {x : ι → 𝓞 K} {I : ι → Set (𝓞 K)} {c : ℝ} {k : ℕ},
        CutWindows e x I L X h β c k →
      let z := fun i => x i + centredOffset e (β*h)
      (∀ {Y : ℝ}, 0 < Y → Y ≤ X/h → ∀ i, ChartInverse e (z i) (I i) Y ∧
        LogBox (z i) (I i) Y h (2*L) A) ∧
      ∀ {g : ι → 𝓞 K → ℂ} {D M R : ℕ}, GoodVertices e z I g X h D M R →
        GoodVertices e x I g X h D M R := by
  have hL' : 1 < 2*L := by linarith
  have hβ' : 0 < 2*β := by positivity
  obtain ⟨A,hA,hbox⟩ := log_boxes e hL' hβ' B j
  obtain ⟨a,ha,h₁⟩ := centred_inside e hL hβ
  obtain ⟨b,hb,_,h₂⟩ := centre_ball e hL hβ
  obtain ⟨d,hd,_,h₃⟩ := centre_ball e hL' hβ'
  refine ⟨A,hA,?_⟩
  filter_upwards [hbox,chart_inverse_windows e hL' hβ' B j,eventually_gt_atTop (0:ℝ),
    log_room a⁻¹ j,log_room b⁻¹ j,log_room d⁻¹ j] with X hbox' hinv hx h₄ h₅ h₆
  intro a' b' i u h w ι x I c k hw z
  have hh : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) w.side_lower
  have ha' : (h:ℝ) ≤ a*X := (inv_mul_le_iff₀ ha).mp ((le_div_iff₀ hh).mp
    (h₄ _ hh w.side_upper))
  have hb' : (h:ℝ) ≤ b*X := (inv_mul_le_iff₀ hb).mp ((le_div_iff₀ hh).mp
    (h₅ _ hh w.side_upper))
  have hd' : (h:ℝ) ≤ d*X := (inv_mul_le_iff₀ hd).mp ((le_div_iff₀ hh).mp
    (h₆ _ hh w.side_upper))
  have ho (i) : z i-x i ∈ centredBox e (β*h) := by
    unfold z
    rw [add_sub_cancel_left]
    exact offset_mem e _
  have hz : CutWindows e z I (2*L) X h (2*β) c k := by
    refine ⟨fun i => h₁ X _ hx hh ha' _ (hw.centre i) _ (ho i),?_,hw.region,?_⟩
    · intro i j hij
      simpa only [z,add_sub_add_right_eq_sub] using hw.apart i j hij
    intro i n hn
    rw [mul_assoc]
    exact shifted_site (by positivity) (hw.sites i n hn)
  refine ⟨fun hy hy' i => ⟨hinv w hz hy.ne' i,hbox' w hz hy.le hy' i⟩,?_⟩
  intro g D M R hgood
  exact hgood.recenter (fun i => (h₂ hx hh hb' _ (hw.centre i) _ (ho i)).2)
    (fun i n hn => (h₃ hx hh hd' _ (hz.centre i) n (hz.sites i n hn)).2)

end SarnakK.PrimeTransfer.ArchPeriod
