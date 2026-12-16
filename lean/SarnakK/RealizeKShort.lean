module

public import SarnakK.RealizeKInterpolate
public import SarnakK.RealizeKEnergy
public import SarnakK.RealizeKTwo

/-!
# A filtered interval inverse theorem for lengths up to 2^D

At this scale one torus progression works for all functions. The
observable can interpolate arbitrary bounded data on the progression,
so its correlation with the data is exactly the mean square.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators

variable {k s z C N D : ℕ} {f : ℤ → ℝ}

theorem filtered_short (hk : 0 < k) (hs : 0 < s) (hz : 0 < z) (hD : 8 ≤ D)
    (hd : (4*z)^(2^k) ≤ D) (hN : 0 < N) (hl : N ≤ 2^D)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) k f) :
    ∃ r ≤ D, ∃ T : Table r s D, ∃ F : T.G → ℂ, T.BoundedTest F ∧
      ∃ g : ℤ → T.G, T.Adapted g ∧
        (D:ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * F (g n)‖ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hn : (positiveInterval N).Nonempty :=
    Finset.card_pos.mp (by rwa [positive_card])
  obtain ⟨F,hF,hg⟩ := Torus.interpolation hs hD hn hl hf
  have hD' : 2 ≤ D := by omega
  let v := Torus.frequency D
  refine ⟨D,le_rfl,Torus.table D hs hD',F,hF,Torus.linear v,Torus.adapted v hs hD',?_⟩
  refine le_trans ?_ (sample_correlation (F ∘ Torus.linear v) hg).ge
  refine le_trans ?_ (uniformity_energy hN hz hf hu)
  rw [inv_pow,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hd)

theorem filtered_of_long (hk : 0 < k) (hs : 0 < s) (hCs : ∀ z, 0 < z → s ≤ budget C z)
    (hC : 2^k + 1 ≤ C)
    (hlong : ∀ z : ℕ, 0 < z → ∀ N : ℕ, 2^budget C z < N → ∀ f : ℤ → ℝ,
      (∀ n ∈ positiveInterval N, |f n| ≤ 1) →
      (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) k f →
      ∃ r ≤ budget C z, ∃ T : Table r s (budget C z),
        ∃ F : T.G → ℂ, T.BoundedTest F ∧ ∃ g : ℤ → T.G, T.Adapted g ∧
          (budget C z : ℝ)⁻¹ ≤ ‖𝔼 n ∈ positiveInterval N, (f n:ℂ) * F (g n)‖) :
    FilteredAt k s C := by
  intro z hz
  refine ⟨hCs z hz,?_⟩
  intro N hN f hf hu
  rcases le_or_gt N (2^budget C z) with hl|hl
  · have hb : budget (2^k+1) z ≤ budget C z :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) hC)
    have hD := (budget_eight (2^k) hz).trans hb
    exact filtered_short hk hs hz hD ((budget_power _ z).trans hb) (by omega) hl hf hu
  exact hlong z hz N hl f hf hu

end SarnakK.Hecke.CoordinateInverse
