module

public import SarnakK.HeckeBridgeSignals
public import SarnakK.InverseOrders

/-!
# A coordinate formulation of the interval input

At fixed accuracy the inverse theorem supplies a fixed finite list of
presentations, but the Lipschitz observable and polynomial trajectory
can depend on the length and the test. The reduction to internal wave
families uses no quantitative information on the inverse thresholds.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open Filter
open scoped Classical ComplexConjugate BigOperators

def CoordinateInverse (s : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Γ : Finset Presentation, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ 1) →
      η ≤ boxUniformity (intSegment N) s g →
      ∃ p ∈ Γ, ∃ F, p.chart.Observable p.L F ∧
      ∃ x : ℤ → Space p.dim, Trajectory p.degree x ∧
        δ ≤ ‖𝔼 n ∈ intSegment N, (g n:ℂ) * conj (F (x n))‖

theorem correlation_error {N : ℕ} (hN : 0 < N) {g : ℤ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    {u w : ℤ → ℂ} {ε : ℝ} (h : ∀ n, ‖u n-w n‖ ≤ ε) :
    ‖(𝔼 n ∈ intSegment N, (g n:ℂ)*u n) - (𝔼 n ∈ intSegment N, (g n:ℂ)*w n)‖ ≤ ε := by
  rw [← Finset.expect_sub_distrib,Finset.expect_eq_sum_div_card,norm_div,
    Complex.norm_natCast,card_intSegment,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have he (n : ℤ) : ‖(g n:ℂ)*u n - (g n:ℂ)*w n‖ ≤ ε := by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg n)).trans (h n)
  exact (Finset.sum_le_sum (fun n _ => he n)).trans_eq
    (by rw [Finset.sum_const,card_intSegment,nsmul_eq_mul,mul_comm])

theorem CoordinateInverse.finite {s : ℕ} (hi : CoordinateInverse s) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset Letter, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ g : ℤ → ℝ, (∀ n, |g n| ≤ 1) →
      η ≤ boxUniformity (intSegment N) s g →
      ∃ w ∈ signals T, δ ≤ ‖𝔼 n ∈ intSegment N, (g n:ℂ)*w n‖ := by
  obtain ⟨Γ,δ,hδ,hd⟩ := hi η hη
  obtain ⟨T,hT⟩ := freeze Γ (half_pos hδ)
  refine ⟨T,δ/2,half_pos hδ,?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with N h hN
  intro g hg hu
  obtain ⟨p,hp,F,hF,x,hx,hlarge⟩ := h g hg hu
  obtain ⟨w,hw,hclose⟩ := hT p hp F hF x hx
  have herr := correlation_error (u := fun n => conj (F (x n))) hN hg hclose
  have htri := norm_sub_norm_le
    (𝔼 n ∈ intSegment N, (g n:ℂ)*conj (F (x n)))
    (𝔼 n ∈ intSegment N, (g n:ℂ)*w n)
  exact ⟨w,hw,by linarith only [htri,herr,hlarge]⟩

def CofinalInverse : Prop := ∀ s : ℕ, ∃ t ≥ s, CoordinateInverse t

theorem CofinalInverse.interval (h : CofinalInverse) :
    ∃ T : ℕ → Finset Letter, ∀ s : ℕ, 2 ≤ s → IntervalInverse (fun k => signals (T k)) s := by
  choose t ht hi using h
  choose b δ hδ hb using fun s n : ℕ =>
    (hi s).finite (by positivity : (0:ℝ) < 1/((n:ℝ)+1))
  let T (m : ℕ) := b m.unpair.1 m.unpair.2
  refine ⟨T,inverse_of_cofinal fun s => ⟨t s,ht s,?_⟩⟩
  intro η hη
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hη
  refine ⟨Nat.pair s n,δ s n,hδ s n,?_⟩
  filter_upwards [hb s n] with N hN
  intro g hg hu
  obtain ⟨w,hw,hw'⟩ := hN g hg (hn.le.trans hu)
  exact ⟨w,by simpa only [T,Nat.unpair_pair] using hw,signals_unit hw,hw'⟩

end SarnakK.Malcev
