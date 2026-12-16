module

public import SarnakK.KaiKEuler

/-!
# Positivity and local obstructions

The Euler product is positive exactly when at every prime there is a
simultaneous admissible residue class. With an obstruction the product
is zero, even if some of the obstructing primes are ramified.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {d t p : ℕ}
local notation "dK" => Module.finrank ℚ K


variable (b : Fin t → 𝓞 K) {L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K}

/-- A single local test on the lattice in the statement of the estimate. -/
def Admissible (b : Fin t → 𝓞 K) (L : Fin t → (Fin d → ℤ) →ₗ[ℤ] 𝓞 K) (p : ℕ) : Prop :=
  ∃ z : Fin d → ZMod p, ∀ j, ∀ P : Ideal (𝓞 K), P.IsPrime →
    (p : 𝓞 K) ∈ P → b j + L j (lift z) ∉ P

theorem beta_pos (h : p.Prime → Admissible b L p) : 0 < beta b L p := by
  rw [beta]
  split
  · rename_i hp
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have hu : 0 < Nat.card (ModRing K p)ˣ := by
      let _ : Finite (ModRing K p) := modRing_finite K hp.pos
      exact Nat.card_pos
    obtain ⟨z,hz⟩ := h hp
    have hp' := hp.pos
    refine mul_pos (by positivity) (Finset.expect_pos' (fun _ _ => ?_) ?_)
    · split <;> simp
    exact ⟨z,Finset.mem_univ _,by rw [ite_eq_left hz]; exact zero_lt_one⟩
  exact zero_lt_one

theorem beta_eq_zero (hp : p.Prime) (h : ¬ Admissible b L p) : beta b L p = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [beta,dite_eq_left hp]
  rw [show (𝔼 z : Fin d → ZMod p,
      if ∀ j, ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P →
        b j + L j (lift z) ∉ P then (1:ℝ) else 0) = 0 from ?_,mul_zero]
  exact Finset.expect_eq_zero fun z _ => ite_eq_right (fun hz => h ⟨z,hz⟩)

variable (ht : 2 ≤ t) (hL : ∀ j k, j ≠ k →
    Finite (𝓞 K ⧸ LinearMap.range ((L j).domRestrict (LinearMap.ker (L k)))))

include ht hL in
theorem product_eq_zero (hp : p.Prime) (h : ¬ Admissible b L p) :
    (∏' p, beta b L p) = 0 := by
  apply tendsto_nhds_unique (beta_partial_products ht hL b)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop p] with N hN
  exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) (beta_eq_zero b hp h)).symm

include ht hL in
theorem product_pos_iff :
    0 < (∏' p, beta b L p) ↔ ∀ p : ℕ, p.Prime → Admissible b L p := by
  constructor
  · intro h p hp
    by_contra hx
    exact h.ne' (product_eq_zero b ht hL hp hx)
  intro h
  have hs : Summable (fun p => Real.log (beta b L p)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_beta_sub_one ht hL b)
  have he : ∀ p, Real.exp (Real.log (beta b L p)) = beta b L p :=
    fun p => Real.exp_log (beta_pos b (h p))
  have hl := hs.tendsto_sum_tsum_nat.rexp
  simp only [Real.exp_sum,he] at hl
  exact (tendsto_nhds_unique hl (beta_partial_products ht hL b)) ▸ Real.exp_pos _

end SarnakK.PrimeClasses.Kai
