module

public import SarnakK.LawEntropyPowers

/-!
# Starting all the slot ranges at the seed exponent

One first exponent works simultaneously for all stages and both quota
regimes. The quantization can be chosen independently of the seed word.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke Seed CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}

theorem bins_small (K : Type) [Field K] [NumberField K] (C : ℕ)
    {c : ℝ} (hc : 0 ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, a * bins K C (meshSize (Module.finrank ℚ K) c n) ≤ (2:ℝ)^n := by
  let t := (C:ℝ) * meshCoeff (Module.finrank ℚ K) c + 1
  filter_upwards [power_two (a * t^(dim K)) (2*dim K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with n hn hu hl
  change 1 ≤ Real.log (n:ℝ) at hl
  have h : (C:ℝ) * meshSize (Module.finrank ℚ K) c n + 1 ≤ t * (n:ℝ)^2 := by
    unfold t
    nlinarith only [mul_le_mul_of_nonneg_left (mesh_le (Module.finrank ℚ K) hu hl hc) (Nat.cast_nonneg C),
      one_le_pow₀ (n := 2) hu]
  rw [bins,card]
  push_cast
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (dim K)) ha).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact hn

theorem bins_log (K : Type) [Field K] [NumberField K] (C : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, Real.log (bins K C (meshSize (Module.finrank ℚ K) c n)) ≤ n := by
  filter_upwards [bins_small K C hc zero_le_one] with n hn
  rw [one_mul] at hn
  refine (Real.log_le_log (bins_pos K _ _) hn).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

theorem launch (P : Source A) (C : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Mesh K C (meshSize (Module.finrank ℚ K) c n),
      ∃ B : Chain P G n, B.first = initial n := by
  have hp := P.pos
  filter_upwards [bins_small K C hc (by positivity : 0 ≤ 8/P.c),
    power_two (2*(P.c+2)*606^6) 12,eventually_ge_atTop (max P.N 5),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with n hb hq hn hu hl
  intro G
  change 1 ≤ Real.log (n:ℝ) at hl
  have h₁ : n ≤ initial n := by
    have h : (2:ℕ)^n ≤ initial n := by exact_mod_cast initial_lower n
    exact Nat.lt_two_pow_self.le.trans h
  refine ⟨⟨initial n,hu,hl,Nat.le_add_left _ _,(le_max_left _ _).trans (hn.trans h₁),
    (le_max_right _ _).trans (hn.trans h₁),?_,?_⟩,rfl⟩
  · rw [div_mul_eq_mul_div] at hb
    exact ((div_le_iff₀ hp).mp (hb.trans (initial_lower n))).trans_eq (mul_comm _ _)
  · intro i
    refine (mul_le_mul_of_nonneg_left (quota_le hu hl i) (by positivity :
      0 ≤ 2*(P.c+2))).trans ?_
    rw [← mul_assoc]
    exact hq.trans (initial_lower n)

theorem thin (K : Type) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, ∀ {A : BallSupply K} {C L : ℕ} {P : Source A} {G : Mesh K C L},
      ∀ B : Chain P G n, ∀ j < depth n, ∑ s, ((B.layer j).v s)⁻¹ ≤ 1/12 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (slot_scale_uniform (1/12) (by norm_num))] with n hn
  intro A C L P G B j hj
  refine (hn (fun i : Fin (width n) => j * width n + i.val)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) ?_).le
  intro i
  change _ < depth n * width n
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (show j+1 ≤ depth n from hj))
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left i.isLt _

end SarnakK.OrdinaryLaw.EntropyGrid
