module

public import SarnakK.BoundedVertical
public import SarnakK.RowSignZero

/-!
# A replacement estimate for complex words at the exact differencing order
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

variable {G R ι : Type} [AddCommGroup G] [CommRing R] [Fintype R]

/-- Keep the model as one of the discarded forms. The distinguished
function is allowed to be an arbitrary complex word. -/
theorem complex_vertical_power {B : Finset G} {ρ : G →+ R} (hB : PreservesDiff B ρ)
    (t : Finset ι) (j : ι) (hj : j ∈ t)
    (a : ι → R) (ha : ∀ i ∈ t.erase j, IsUnit (a j - a i))
    (w : ι → R → ℂ) (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1)
    (M : R → ℂ) {C : ℝ} (hC : 0 < C) (hM : ∀ x, ‖M x‖ ≤ C)
    (f : G → ℂ) (hword : w j = extendZero B ρ f) :
    ‖residueMean t a w M‖ ^ (2^t.card : ℕ) ≤
      C ^ (2^t.card : ℕ) * complexBoxUniformity B t.card f ^ (2^t.card : ℕ) := by
  let φ (i : ι) := if i = j then verticalHom R else slopeHom (a i)
  let v (i : ι) (x : R) := if i = j then M x / (C : ℂ) else w i x
  have hv (i : ι) (hi : i ∈ t) (x : R) : ‖v i x‖ ≤ 1 := by
    by_cases hij : i = j
    · simp only [v, ite_eq_left hij, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hC]
      exact (div_le_one hC).mpr (hM x)
    · simpa only [v, ite_eq_right hij] using hw i hi x
  have ht (i : ι) (hi : i ∈ t) : ∃ d : R →+ R × R,
      (∀ h, slopeHom (a j) (d h) = h) ∧ (∀ h, φ i (d h) = 0) := by
    by_cases hij : i = j
    · rw [show φ i = verticalHom R by simp [φ, hij]]
      refine ⟨(AddMonoidHom.id R).prod (0 : R →+ R), ?_, fun _ => rfl⟩
      intro h
      change h + a j * 0 = h
      simp
    · rw [show φ i = slopeHom (a i) by simp [φ, hij]]
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp (ha i (Finset.mem_erase.mpr ⟨hij, hi⟩))
      refine ⟨shiftDirection (a i) u, ?_, shiftDirection_zero (a i) u⟩
      intro h
      change -(a i * (u * h)) + a j * (u * h) = h
      calc
        _ = (u * (a j - a i)) * h := by ring
        _ = h := by rw [hu, one_mul]
  let F (z : R × R) := w j (slopeHom (a j) z) * ∏ i ∈ t, v i (φ i z)
  have hmean : residueMean t a w M = (C : ℂ) * 𝔼 z, F z := by
    rw [residueMean, Finset.mul_expect]
    refine Finset.expect_congr rfl fun z _ => ?_
    have he : (∏ i ∈ t.erase j, v i (φ i z)) =
        ∏ i ∈ t.erase j, w i (slopeForm (a i) z) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij := (Finset.mem_erase.mp hi).1
      simp [v, φ, hij, slopeHom]
    unfold F
    rw [← Finset.mul_prod_erase t (fun i => v i (φ i z)) hj, he,
      ← Finset.mul_prod_erase t (fun i => w i (slopeForm (a i) z)) hj]
    have hjv : v j (φ j z) = M z.2 / (C : ℂ) := by simp [v, φ, verticalHom]
    rw [hjv]
    have hc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
    rw [mul_left_comm (C : ℂ), ← mul_assoc (C : ℂ), mul_div_cancel₀ _ hc,
      mul_left_comm (M z.2), show slopeHom (a j) z = slopeForm (a j) z from rfl]
  have hp := Finset.card_pos.mpr (show t.Nonempty from ⟨j, hj⟩)
  have hpow : ‖𝔼 z, F z‖ ^ (2 ^ t.card) ≤ gowersPower (t.card-1) (w j) :=
    generalized_von_neumann t ⟨j,hj⟩ (slopeHom (a j)) φ ht (w j) v hv
  rw [hword] at hpow
  have hbox := complexPower_extendZero_le hB (t.card - 1) f
  rw [Nat.sub_add_cancel hp] at hbox
  rw [hmean,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,mul_pow]
  exact mul_le_mul_of_nonneg_left (hpow.trans hbox) (by positivity)

private theorem lower_degree_error {x E δ : ℝ} {p : ℕ}
    (hx : 0 ≤ x) (hδ : 0 < δ) (hp : 0 < p) (he : x^p ≤ E) :
    x ≤ δ + (δ⁻¹)^(p-1) * E := by
  rcases le_total x δ with h|h
  · exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) ((pow_nonneg hx _).trans he)))
  apply le_add_of_nonneg_of_le hδ.le
  rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
  calc
    _ ≤ x^(p-1) * x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le h _) hx
    _ = x^p := by rw [← pow_succ,Nat.sub_add_cancel hp]
    _ ≤ E := he

/-- Only the discrepancy carries the unbounded arithmetic weight. -/
theorem complex_replace {A B : Finset G} {ρ : G →+ R} (hA : PreservesDiff A ρ)
    (hB : PreservesDiff B ρ) (t : Finset ι) (ht : 2 ≤ t.card) (j : ι) (hj : j ∈ t)
    (a : ι → R) (ha : ∀ i ∈ t.erase j, IsUnit (a j - a i))
    (w : ι → R → ℂ) (hw : ∀ i ∈ t, ∀ x, ‖w i x‖ ≤ 1)
    (P M : G → ℝ) {C δ : ℝ} (hC : 0 < C) (hM : ∀ x ∈ A, |M x| ≤ C) (hδ : 0 < δ)
    (hsmall : boxUniformity A t.card (fun y => P y - M y) ≤ δ)
    (f : G → ℂ) (hword : w j = extendZero B ρ f) :
    ‖residueMean t a w (extendZero A ρ (fun y => (P y:ℂ)))‖ ≤
      2 * δ + ((δ⁻¹)^(2^t.card-1) * C ^ (2^t.card : ℕ)) *
        complexBoxUniformity B t.card f ^ (2^t.card : ℕ) := by
  let Z (g : G → ℝ) := extendZero A ρ (fun y => (g y:ℂ))
  have he : (fun x => Z P x - Z M x) =
      extendZero A ρ (fun y => ((P y - M y : ℝ) : ℂ)) := by
    funext x
    by_cases h : ∃ y ∈ A, ρ y = x <;> simp [Z,extendZero,h]
  have hM' : ∀ x, ‖Z M x‖ ≤ C := by
    intro x
    by_cases h : ∃ y ∈ A, ρ y = x
    · obtain ⟨y,hy,rfl⟩ := h
      rw [show Z M (ρ y) = _ from extendZero_apply hA (fun y => (M y:ℂ)) hy,
        Complex.norm_real,Real.norm_eq_abs]
      exact hM y hy
    simpa [Z,extendZero,h] using hC.le
  have hd : ‖residueMean t a w (Z P) - residueMean t a w (Z M)‖ ≤ δ := by
    rw [residueMean_sub,he]
    have h := vertical_von_neumann t (Finset.card_pos.mp (by omega)) a
      (extendZero A ρ (fun y => ((P y - M y : ℝ) : ℂ))) w hw
    have hb := phased_box_bound hA t.card ht (fun y => P y - M y) (fun _ => 1)
      (by simp) (by simp)
    simp only [one_mul] at hb
    apply le_trans _ hsmall
    by_contra! hh
    exact (pow_lt_pow_left₀ hh (boxUniformity_nonneg _ (by omega) _)
      (by positivity : (2:ℕ)^t.card ≠ 0)).not_ge (h.trans hb)
  have hm := lower_degree_error (norm_nonneg _) hδ (by positivity)
    (complex_vertical_power hB t j hj a ha w hw (Z M) hC hM' f hword)
  refine (norm_le_norm_sub_add (residueMean t a w (Z P)) (residueMean t a w (Z M))).trans ?_
  exact (add_le_add hd hm).trans_eq (by ring)

end SarnakK
