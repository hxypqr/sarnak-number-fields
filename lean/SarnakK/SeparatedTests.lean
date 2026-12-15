module

public import SarnakK.DenseTests

/-!
# Separating centres with a single residue class

A fibre of the integral coordinate map modulo m has separation m in
the maximum over embeddings. The largest fibre retains a fraction
at least 1 / m^D. Selecting the fibre restricts the list of tests
without any new choice of test at a surviving site.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter NumberField
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

def SeparatedCentres (A : Finset (𝓞 K)) (m : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ φ : K →+* ℂ, (m : ℝ) ≤ ‖φ (x : K) - φ (y : K)‖

theorem separate_centres (e : Coordinates K) (A : Finset (𝓞 K)) {m : ℕ} (hm : 0 < m) :
    ∃ B ⊆ A, SeparatedCentres B m ∧ A.card ≤ m ^ Module.finrank ℚ K * B.card := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let Z := Fin (Module.finrank ℚ K) → ZMod m
  let f : 𝓞 K → Z := fun x j => (e x j : ZMod m)
  let B (z : Z) := A.filter fun x => f x = z
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (fun u => (B u).card)
    Finset.univ_nonempty
  refine ⟨B z, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    have hf : f x = f y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hd (j : Fin (Module.finrank ℚ K)) : (m : ℤ) ∣ e (x - y) j := by
      apply (CharP.intCast_eq_zero_iff (ZMod m) m _).mp
      rw [map_sub, Pi.sub_apply, Int.cast_sub, sub_eq_zero]
      exact congrFun hf j
    choose t ht using hd
    let a := e.symm t
    have ha : x - y = (m : 𝓞 K) * a := by
      apply e.injective
      rw [← nsmul_eq_mul, map_nsmul]
      funext j
      rw [Pi.smul_apply, nsmul_eq_mul, ht, show e a = t from e.apply_symm_apply t]
    by_contra! hsmall
    have hzero : a = 0 := by
      apply integral_eq_zero_of_small_conjugates
      intro φ
      have hlt := hsmall φ
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
        ← map_sub, ← map_sub, ha, map_mul, map_natCast, map_mul, map_natCast,
        norm_mul, Complex.norm_natCast] at hlt
      exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt :
        (m : ℝ) * ‖φ (a : K)‖ < (m : ℝ) * 1) (by positivity)
    exact hxy (sub_eq_zero.mp (by rw [ha,hzero,mul_zero]))
  · have hcount (u : Z) : (B u).card = ∑ x ∈ A, if f x = u then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [B]
    calc
      A.card = ∑ u : Z, (B u).card := by
        simp only [hcount]
        rw [Finset.sum_comm]
        have hone (x : 𝓞 K) : (∑ u : Z, if f x = u then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single (f x)]
          · exact ite_eq_left rfl
          · intro y _ hne
            exact ite_eq_right (Ne.symm hne)
          · exact fun h => (h (Finset.mem_univ _)).elim
        simp only [hone, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _u : Z, (B z).card := Finset.sum_le_sum hz
      _ = _ := by simp [Z, ZMod.card]

/-- The separation constant may depend on the significance threshold.
The bound is measured in units of (X/h)^D, with no division at h=0. -/
def SparseSeparatedTests (e : Coordinates K) (tests : ℕ → Set (𝓞 K → ℂ)) : Prop :=
  ∀ k : ℕ, ∀ L : ℝ, 1 < L → ∀ (h : ℕ → ℕ) (X : ℕ → ℝ),
    Tendsto h atTop atTop → Tendsto X atTop atTop → Subpower h X →
    ∀ ρ : ℝ, 0 < ρ → ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∀ A : Finset (𝓞 K), A ⊆ annulus K L (X j) → SeparatedCentres A (C * h j) →
      ∀ w : ↥A → AdmissibleTests (tests k),
        (∀ n : ↥A, ρ ≤ testCorrelation e (h j) n.val (w n).val) →
        (h j : ℝ) ^ Module.finrank ℚ K * A.card ≤ δ * X j ^ Module.finrank ℚ K

theorem sparse_of_separated {e : Coordinates K} {tests : ℕ → Set (𝓞 K → ℂ)}
    (H : SparseSeparatedTests e tests) : SparseTests e tests := by
  intro k L hL h X hh hX hslow ρ hρ δ hδ
  obtain ⟨C,hC,hbound⟩ := H k L hL h X hh hX hslow ρ hρ
  let d := Module.finrank ℚ K
  have hpos : 0 < (C : ℝ) ^ d := by positivity
  filter_upwards [hh.eventually (eventually_gt_atTop 0),
    hbound (δ / (C : ℝ) ^ d) (by positivity)] with j hj hu
  intro A ha w hw
  obtain ⟨B,hba,hsep,hcount⟩ := separate_centres e A (Nat.mul_pos hC hj)
  let v : ↥B → ↥A := fun n => ⟨n.val, hba n.property⟩
  have hb := hu B (hba.trans ha) hsep (fun n => w (v n)) (fun n => hw (v n))
  calc
    (A.card : ℝ) ≤ ((C:ℝ) * h j) ^ d * B.card := by exact_mod_cast hcount
    _ = (C : ℝ) ^ d * ((h j : ℝ) ^ d * B.card) := by rw [mul_pow, mul_assoc]
    _ ≤ (C : ℝ) ^ d * (δ / (C : ℝ) ^ d * X j ^ d) :=
      mul_le_mul_of_nonneg_left hb hpos.le
    _ = δ * X j ^ d := by rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']

end SarnakK
