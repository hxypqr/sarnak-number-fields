module

public import SarnakK.PlaneKSize
public import SarnakK.PlaneKMatch
public import SarnakK.SignBridgeGraphParams

/-!
# Thresholds for high derivatives, chart radii and graph density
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


open SimLift MarkGraph Flatten Filter

theorem vertex_derivative_bounds (e : Coordinates K) (L : ℝ) (s k : ℕ) :
    let u₀ := k+s+1
    let d := 2*u₀
    ∀ᶠ X : ℝ in atTop, ∀ {T : ℝ}, 1 ≤ T → X ≤ T^2 →
      ∀ z ∈ annulus K L X, ∀ P : MvPolynomial J ℝ, P.totalDegree ≤ s →
        (∀ a, a ≠ 0 → |P.coeff a| ≤ X^k) →
        Level (liftedJet e z T P) (d+1) T 1 ∧
          ∀ j, |liftedJet e z T P j 0 Fin.elim0 0| ≤ X^u₀ := by
  intro u₀ d
  obtain ⟨C,hc,h⟩ := liftedJet_bound e L s (d+1)
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1:ℝ)] with X hC hx
  intro T ht hT z hz P hd hp
  have hx' := zero_lt_one.trans_le hx
  have ht' := zero_lt_one.trans_le ht
  have h₀ : C*X^k*X^s ≤ X^u₀ := by
    unfold u₀
    rw [pow_succ',pow_add,← mul_assoc]
    gcongr
  have h₁ : X^u₀ ≤ T^(d+1+1) := by
    refine (pow_le_pow_left₀ hx'.le hT u₀).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht (by unfold d; omega)
  have hh := h hx ht' (by positivity : 0 < X^k) z hz P hd hp
  refine ⟨fun j α u hu => (hh j (d+1) le_rfl α u hu).trans ?_,?_⟩
  · exact (div_le_one (by positivity)).mpr (h₀.trans h₁)
  intro j
  refine (hh j 0 (Nat.zero_le _) Fin.elim0 0 (by simpa using ht'.le)).trans ?_
  exact (div_le_self (by positivity) (one_le_pow₀ ht)).trans h₀

theorem window_derivative_room (v J₀ : ℕ) (hv : 0 < v) (B : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {a b i u H D t : ℕ}, MarkedWindow a b B J₀ i u H X →
      D^t ≤ 2^i → 0 < v*H ∧ X ≤ (X/((v*H:ℕ):ℝ))^2 ∧
        (D:ℝ)^t ≤ X/((v*H:ℕ):ℝ) := by
  filter_upwards [log_room ((v:ℝ)^2) (J₀*2),eventually_gt_atTop (0:ℝ)] with X hr hx
  intro a b i u H D t hw hpow
  have hH : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hw.side_lower
  have h' := hr ((H:ℝ)^2) (by positivity)
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hw.side_upper _)
  have h₀ : ((v*H:ℕ):ℝ)^2 ≤ X := by
    rw [Nat.cast_mul,mul_pow]
    exact (le_div_iff₀ (by positivity)).mp h'
  have hH' := Nat.cast_pos.mp hH
  have h₁ : X ≤ (X/((v*H:ℕ):ℝ))^2 := by
    rw [div_pow,le_div_iff₀ (by positivity),sq X]
    exact mul_le_mul_of_nonneg_left h₀ hx.le
  have hD : (D:ℝ)^t ≤ (2:ℝ)^i := by exact_mod_cast hpow
  refine ⟨Nat.mul_pos hv (Nat.cast_pos.mp hH),h₁,hD.trans ?_⟩
  have hh := hw.small_upper.trans ((Real.log_le_self hx.le).trans h₁)
  exact le_of_sq_le_sq hh (by positivity)

theorem scalar_volume {D Y N α F : ℝ} {t m : ℕ} (hD : 1 ≤ D) (hα : α ≤ D)
    (ht : m+1 ≤ t) (hY : 0 ≤ Y) (hF : Y*N^2 ≤ D^m * F) :
    (D^t)⁻¹*(α*Y)*N^2 ≤ F := by
  have hd := zero_lt_one.trans_le hD
  have h₀ : 0 ≤ F := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ Y*N^2).trans hF)
    (by positivity : 0 < D^m)
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity : 0 < D^t),mul_assoc α]
  refine (mul_le_mul hα hF (by positivity) hd.le).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD ht) h₀

end SarnakK.PrimeTransfer.ArchPeriod
