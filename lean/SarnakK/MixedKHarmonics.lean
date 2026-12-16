module

public import SarnakK.MixedKChart

/-!
# Testing an aligned frequency with successive powers of its character
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency SimLift MixedCentral
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)

variable {R : ArchPeriod K} {χ : R.Torus →ₜ* Circle}
  {a : Fin (Module.finrank ℚ K) → ℝ} {δ ρ Y C W ε η : ℝ} {P : ℕ}
  {Z Q : Finset (𝓞 K)} {E F : Arcs Z Q}

theorem harmonic_eval (χ : R.Torus →ₜ* Circle) (i : ℕ) (x : R.Torus) :
    (χ^i) x = (χ x)^i := by
  let f : (R.Torus →ₜ* Circle) →* Circle := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  exact map_pow f χ i

theorem HasRow.quotient (h : HasRow χ a) (i j : ℕ) :
    HasRow (χ^i / χ^j) (((i:ℝ)-j) • a) := by
  intro x
  change (χ^i) (R.project x) / (χ^j) (R.project x) = _
  rw [harmonic_eval,harmonic_eval,h,← Circle.exp_natCast_mul,← Circle.exp_natCast_mul,
    ← Circle.exp_sub,← sub_mul]
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem HasRow.harmonics (h : HasRow χ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (ht : (dK:ℝ)*((P*‖a‖)*(2*δ)) ≤ 1/4) (hl : 16/ρ < ‖a‖)
    (i j : Fin P) (hij : i ≠ j) :
    R.Calm δ (χ^i.val / χ^j.val) ∧ R.Fast ρ (χ^i.val / χ^j.val) := by
  have h₁ : 1 ≤ |(i.val:ℝ)-j.val| := by
    rcases lt_or_gt_of_ne hij with hi|hi
    · apply le_trans _ (neg_le_abs _)
      have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hi)
      linarith
    apply le_trans _ (le_abs_self _)
    have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hi)
    linarith
  have h₂ : |(i.val:ℝ)-j.val| ≤ (P:ℝ) := by
    rw [abs_le]
    have hi : (i.val:ℝ) < P := by exact_mod_cast i.isLt
    have hj : (j.val:ℝ) < P := by exact_mod_cast j.isLt
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val,Nat.cast_nonneg (α:=ℝ) j.val]
  refine ⟨(h.quotient _ _).calm hδ' ?_,(h.quotient _ _).fast hρ hρ' ?_⟩
  · rw [_root_.norm_smul,Real.norm_eq_abs]
    apply le_trans _ ht
    gcongr
  rw [_root_.norm_smul,Real.norm_eq_abs]
  exact hl.trans_le (le_mul_of_one_le_left (norm_nonneg _) h₁)

theorem circle_power_bound (z : Circle) (i : ℕ) :
    ‖((z^i:Circle):ℂ)-1‖ ≤ i*‖(z:ℂ)-1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (circle_mul_distance _ _).trans (add_le_add ih le_rfl)

theorem PacketBound.harmonics (hp : R.PacketBound E Y C W δ ρ ε)
    (h : HasRow χ a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2)
    (hP : 0 < P) (ht : (dK:ℝ)*((P*‖a‖)*(2*δ)) ≤ 1/4) (hl : 16/ρ < ‖a‖)
    (hη : P*η ≤ 1/2) (hF : F ⊆ E)
    (v : ↥Z → Circle)
    (hv : ∀ x y p q, ((x,q),(y,p)) ∈ F →
      ‖(((v x * χ (R.point p.val))/(v y * χ (R.point q.val)) : Circle):ℂ) - 1‖ ≤ η) :
    Y/(Q.card:ℝ)^2 * (F.card:ℝ) ≤ 4*(C/(P:ℝ)*(Z.card:ℝ)^2 + ε^2*W*Z.card) := by
  rw [← Fintype.card_fin P] at hη ⊢
  apply hp (B:=Fin P) (by rw [Fintype.card_fin]; positivity)
    (fun i => χ^i.val) (h.harmonics hδ hδ' hρ hρ' ht hl)
    (fun i x => ((v x ^ i.val:Circle):ℂ)) (fun i x => Circle.norm_coe _) F hF
  intro x y p q he i
  rw [harmonic_eval,harmonic_eval,← Circle.coe_mul,← Circle.coe_mul,← Circle.coe_inv_eq_conj,
    ← Circle.coe_mul,← div_eq_mul_inv,← mul_pow,← mul_pow,← div_pow]
  rw [Fintype.card_fin] at hη
  refine (circle_power_bound _ _).trans ((mul_le_mul ?_ (hv x y p q he) (norm_nonneg _)
    (Nat.cast_nonneg _)).trans hη)
  exact Nat.cast_le.mpr i.isLt.le

end SarnakK.PrimeTransfer.ArchPeriod
