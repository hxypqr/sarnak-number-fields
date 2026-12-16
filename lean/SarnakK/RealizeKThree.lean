module

public import SarnakK.RealizeKThreeCyclic
public import SarnakK.PlaneKCyclic
public import SarnakK.PlaneKHeisInverse

/-!
# Unconditional order-three filtered inverse theorem on intervals

At every positive length a large order-three norm gives a correlation
with a quadratic phase on a torus chart. A Heisenberg model realizes
this local phase by a degree-two polynomial nilsequence.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate
open _root_.SarnakK.Hecke.CoordinateInverse.Derivative

variable {N z D : ℕ} {f : ℤ → ℝ}

theorem local_quadratic (hz : 0 < z) (hN : 0 < N) (hD : Cost.total z ≤ D)
    (hf : ∀ n ∈ positiveInterval N, |f n| ≤ 1)
    (hu : (z:ℝ)⁻¹/2 ≤ boxUniformity (positiveInterval N) 3 f) :
    LocalQuadratic D N f := by
  let : NeZero N := ⟨hN.ne'⟩
  have ht := cyclic_lower (k := 2) hz hu
  change ((4*z:ℝ)⁻¹)^8 ≤ _ at ht
  rw [Cost.power_inv] at ht
  obtain ⟨T,r,hr,C,Q,y,χ,hχ⟩ := quadratic_cyclic hz (cyclic_bound hf) ht
  have hd := (Cost.total_four z).trans hD
  have hs : (D:ℝ)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  exact local_of_cyclic y χ C.log Q (by omega) (hr.trans ((Cost.total_rank z).trans hD))
    hs le_rfl C.half C.carry ((Cost.total_correlation hz hr hD).trans hχ)

theorem order_three_local : ∃ C, LocalAt C := by
  obtain ⟨C,hC⟩ := Cost.total_single.envelope
  refine ⟨C,?_⟩
  intro z hz N hN f hf hu
  exact local_quadratic hz (lt_trans (by positivity) hN) (hC z) hf hu

theorem filtered_three : ∃ C, FilteredAt 3 2 C := by
  obtain ⟨C,hC⟩ := order_three_local
  exact ⟨C+12,hC.filtered⟩

end SarnakK.Hecke.CoordinateInverse
