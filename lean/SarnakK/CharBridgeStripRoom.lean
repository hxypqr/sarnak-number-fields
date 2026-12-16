module

public import SarnakK.CharBridgeArch
public import SarnakK.RaisingBridgeVolumes

/-! # Absorption of smooth profile losses by the small dyadic scale -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

theorem window_late (a b B J : ℕ) (hb : 1 < b) {p q : ℕ → Prop}
    (hp : ∀ᶠ i in atTop, p i) (hq : ∀ᶠ u in atTop, q u) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → p i ∧ q u := by
  obtain ⟨i₀,hi⟩ := eventually_atTop.mp hp
  obtain ⟨u₀,hu⟩ := eventually_atTop.mp hq
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (((2:ℝ)^i₀)^a)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^u₀))] with X h₁ h₂
  intro i u H hw
  refine ⟨hi _ ?_,hu _ ?_⟩
  · by_contra! hn
    exact h₁.not_ge (hw.small_lower.trans (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) hn.le) a))
  have hlog : 1 ≤ Real.log X := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans h₂
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    (h₂.trans ((le_self_pow₀ hlog (by omega : b ≠ 0)).trans hw.large_lower))

theorem strip_room {A : BallSupply K} (hA : ThinBall A) (a b B J m : ℕ)
    (hb : 1 < b) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      0 < smoothMass A (stripBump A u) u ∧
      D * ((u:ℝ)+1)^m ≤ smoothMass A (stripBump A u) u * (2:ℝ)^i := by
  obtain ⟨c,hc,h⟩ := A.dyadic_lower
  let M := ((a:ℝ)*B+1)
  have hM : 0 < M := by unfold M; positivity
  have htail := (dyadic_dominates (m+2)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (2*D*M^(m+1)/c)))
  filter_upwards [window_late a b B J hb htail h,smooth_window_mass hA a b B J hb] with X hl hw
  intro i u H hwin
  obtain ⟨⟨hi,hi'⟩,_,hu⟩ := hl hwin
  obtain ⟨hm,hm'⟩ := hw hwin
  have hmass := (div_le_iff₀ (by positivity : 0 < (u:ℝ)+1)).mp (hu.trans hm')
  have h₀ : 0 ≤ Real.log X := (sq_nonneg _).trans hwin.small_upper
  have h₁ : (2:ℝ)^u ≤ 2^(i*(a*B)) := by
    rw [pow_mul,pow_mul]
    exact hwin.large_upper.trans (pow_le_pow_left₀ h₀ hwin.small_lower _)
  have h₂ : (u:ℝ) ≤ i*((a:ℝ)*B) := by
    exact_mod_cast (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h₁
  have hv : (u:ℝ)+1 ≤ M*((i:ℝ)+1) := by
    unfold M
    nlinarith [Nat.cast_nonneg (α:=ℝ) i,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) B)]
  rw [div_le_iff₀ hc] at hi'
  rw [Nat.cast_pow,Nat.cast_ofNat] at hi
  refine ⟨hm,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((u:ℝ)+1))
  calc
    _ = 2*D*((u:ℝ)+1)^(m+1) := by rw [pow_succ]; ring
    _ ≤ 2*D*(M*((i:ℝ)+1))^(m+1) := by gcongr
    _ = 2*D*M^(m+1)*((i:ℝ)+1)^(m+1) := by rw [mul_pow]; ring
    _ ≤ (((i:ℝ)+1)*c)*((i:ℝ)+1)^(m+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = c*((i:ℝ)+1)^(m+2) := by rw [pow_succ _ (m+1)]; ring
    _ ≤ (2*smoothMass A (stripBump A u) u*((u:ℝ)+1)) * (2:ℝ)^i :=
      mul_le_mul hmass hi (by positivity) (by positivity)
    _ = _ := by ring

end SarnakK.PrimeTransfer