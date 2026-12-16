module

public import SarnakK.KaiKGramArch

/-!
# Polylogarithmically many unit parameters for every Gram pairing

The unit set can be chosen independently of both ideals, their
representatives and the function tested in the pairing.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "dK" => Module.finrank ℚ K

def unitSet (e : Coordinates K) (N : ℕ) := fiber e (ceilingNorm K N) 1

theorem unitSet_units (e : Coordinates K) (N : ℕ) :
    ∀ ε ∈ unitSet e N, IsUnit ε := by
  intro ε hε
  exact Ideal.span_singleton_eq_top.mp
    ((Finset.mem_filter.mp hε).2.2.trans Ideal.one_eq_top)

theorem unitSet_size (e : Coordinates K) :
    ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ((unitSet e N).card:ℝ) ≤ Real.log (N:ℝ)^k := by
  obtain ⟨j,hj⟩ := few_generators e
  have ht : Tendsto (ceilingNorm K) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n)
      (fun n => Nat.le_self_pow (Nat.succ_ne_zero _) n) tendsto_id
  refine ⟨j+1,?_⟩
  filter_upwards [ht.eventually hj,logN_tendsto.eventually
    (eventually_ge_atTop (((dK+1:ℕ):ℝ)^j))] with N h hL
  refine (h 1).trans ?_
  rw [ceilingNorm,Nat.cast_pow,Real.log_pow,mul_pow,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hL
    (pow_nonneg ((pow_nonneg (Nat.cast_nonneg _) _).trans hL) _)

theorem ratio_unitSet (e : Coordinates K) {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ {ε u : 𝓞 K}, IsUnit ε → u ≠ 0 →
      (∀ φ : K →+* ℂ, ‖φ (u:K)‖ ≤ C*N) →
      (∀ φ : K →+* ℂ, ‖φ ((ε*u:𝓞 K):K)‖ ≤ C*N) → ε ∈ unitSet e N := by
  obtain ⟨D,_,hD⟩ := coordinates_cap e
  have hp := zero_lt_one.trans_le hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D*C^dK)),
    eventually_gt_atTop 0] with N h hN ε u hε hn hu hv
  have ha := hD (by positivity) ε (ratio_arch (by positivity) hn hu hv)
  have hb : D*(C*N)^dK ≤ (ceilingNorm K N:ℝ) := by
    rw [ceilingNorm,Nat.cast_pow,pow_succ',mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine Finset.mem_filter.mpr ⟨?_,hε.ne_zero,
    (Ideal.span_singleton_eq_top.mpr hε).trans Ideal.one_eq_top.symm⟩
  rw [mem_centredBox]
  exact fun i => ((mem_centredBox _ _ _).mp ha i).trans (Nat.floor_mono hb)

theorem gram_cover (e : Coordinates K) {L : ℝ} (hl : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ((unitSet e N).card:ℝ) ≤ Real.log (N:ℝ)^k ∧
      ∀ {I J T : IdlK} {a b : 𝓞 K}, Balanced L I T a → Balanced L J T b →
        GramCover e N a b T (unitSet e N) (centredBox e (C*N/idealRadius I)) := by
  obtain ⟨C,hc,h⟩ := balanced_arch e hl
  obtain ⟨k,hk⟩ := unitSet_size e
  refine ⟨C,hc,k,?_⟩
  filter_upwards [ratio_unitSet e hc,hk,eventually_gt_atTop 0] with N hN hs hn
  refine ⟨hs,fun {_ _ _ _ b} ha hb => ⟨unitSet_units e N,?_⟩⟩
  intro x hx y hy ε u hε hu he hf
  obtain ⟨h₁,h₂⟩ := h N hn ha hx he
  rw [show ε*b*u = b*(ε*u) by ac_rfl] at hf
  exact ⟨hN hε hu h₂ (h N hn hb hy hf).2,h₁⟩

end SarnakK.PrimeClasses.Kai.Vaughan
