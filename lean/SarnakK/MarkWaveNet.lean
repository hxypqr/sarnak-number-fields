module

public import SarnakK.LatticeMean
public import SarnakK.RowEnclosure
public import SarnakK.HeckeBridgeTower

/-!
# Finite labels on the real cube and the compact quotient

The real and orbit coordinates are rounded separately. A single
residue label covers every period up to a prescribed bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Hecke OrdinaryLaw
open scoped Classical

variable {V : Type} {r m : ℕ}

abbrev Label (r m : ℕ) := Fin r → Fin (2*m+1)

theorem unit_labels (hm : 0 < m) (g : V → Fin r → ℝ) (hg : ∀ v, ‖g v‖ ≤ 1) :
    ∃ π : V → Label r m, ∀ v w, π v = π w → ‖g v-g w‖ ≤ (m:ℝ)⁻¹ := by
  let x := fun v j => (m:ℝ)*(1+g v j)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he (v j) : -(1:ℝ) ≤ g v j ∧ g v j ≤ 1 := by
    have h := (norm_le_pi_norm (g v) j).trans (hg v)
    rwa [Real.norm_eq_abs,abs_le] at h
  have hx (v j) : 0 ≤ x v j :=
    mul_nonneg hp.le (neg_le_iff_add_nonneg'.mp (he v j).1)
  have hu (v j) : ⌊x v j⌋₊ < 2*m+1 := by
    refine Nat.lt_succ_of_le (Nat.cast_le (α := ℝ) |>.mp ?_)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (Nat.floor_le (hx v j)).trans (by
      unfold x
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [(he v j).2]) hp.le)
  refine ⟨fun v j => ⟨_,hu v j⟩,?_⟩
  intro v w h
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hp.le)).mpr
  intro j
  have hj : ⌊x v j⌋₊ = ⌊x w j⌋₊ := congrArg Fin.val (congrFun h j)
  have h₁ := Nat.floor_le (hx v j)
  have h₂ := Nat.floor_le (hx w j)
  have h₃ := Nat.lt_floor_add_one (x v j)
  have h₄ := Nat.lt_floor_add_one (x w j)
  rw [hj] at h₁ h₃
  rw [Pi.sub_apply,Real.norm_eq_abs,← one_div,le_div_iff₀ hp,
    ← abs_of_pos hp,← abs_mul,abs_le]
  unfold x at *
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem unit_position (e : Coordinates K) {N : ℕ} (hN : 0 < N) (x : ↥(cube e N)) :
    ‖pt e N x.val‖ ≤ 1 := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : pt e N x.val = (N:ℝ)⁻¹ • rawTime e x.val := by
    funext j
    change (e x.val j:ℝ) / N = (N:ℝ)⁻¹ * (e x.val j:ℝ)
    rw [div_eq_inv_mul]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_le_iff₀ hn,mul_one]
  exact cube_raw e x.property

theorem label_period {x y : 𝓞 K}
    (h : reduceMod K m.factorial x = reduceMod K m.factorial y) {q : ℕ}
    (hq : 0 < q) (hu : q ≤ m) : reduceMod K q x = reduceMod K q y := by
  have hd : (m.factorial : 𝓞 K) ∣ x-y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ((Nat.cast_dvd_cast (α := 𝓞 K) (Nat.dvd_factorial hq hu)).trans hd))

theorem variable_power {f g : ℕ → ℕ} (hf : TowerBound f) (hg : TowerBound g) :
    TowerBound (fun n => (f n)^(g n)) := by
  refine (hf.mul hg).exp.mono fun n => ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

theorem factorial_bound {f : ℕ → ℕ} (hf : TowerBound f) :
    TowerBound (fun n => (f n).factorial) :=
  (variable_power hf hf).mono fun _ => Nat.factorial_le_pow _

end SarnakK.PrimeTransfer.MarkWave
