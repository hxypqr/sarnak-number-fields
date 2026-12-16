module

public import SarnakK.HeckeBridgeScalarPeriod
public import SarnakK.HeckeBridgeRegular

/-!
# A bounded section for each rescaled triangular lattice
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

variable {m q d D r : ℕ} {I J : Type}
variable {G H : Type} [Group G] [Group H] {X : G → I → ℝ} {Y : H → J → ℝ}
variable {K : Type} [Field K] [NumberField K]

variable {M L : ℕ} {Γ : Subgroup G} {s : G → Fin r → ℝ}

omit [Group G] in
theorem Multiple.of_dvd {x : G} (h : Multiple s m x) (hd : M ∣ m) : Multiple s M x := by
  obtain ⟨k,rfl⟩ := hd
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ⟨(k:ℤ)*a,by rw [ha]; push_cast; ring⟩

theorem scaled_le (h : Contains s Γ M) (hd : M ∣ m) : scaledLattice s m ≤ Γ := by
  rw [scaledLattice,Subgroup.closure_le]
  exact fun x hx => h x (Multiple.of_dvd hx hd)

/-- The only lattice-basis condition needed to select representatives.
It follows from the triangular formula for each right shift. -/
def Axes (s : G → Fin r → ℝ) : Prop :=
  ∀ (i : Fin r) (k : ℤ), ∃ z : G, (∀ j, s z j = if j = i then (k:ℝ) else 0) ∧
    (∀ x j, j < i → s (x*z) j = s x j) ∧ ∀ x, s (x*z) i = s x i + k

theorem Axes.reduce (h : Axes s) (hΓ : Contains s Γ M) (hM : 0 < M)
    (x : G) : ∃ y : G, (y : G ⧸ Γ) = (x : G ⧸ Γ) ∧ ‖s y‖ ≤ M := by
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hh : ∀ k : ℕ, k ≤ r → ∃ y : G, (y : G ⧸ Γ) = (x : G ⧸ Γ) ∧
      ∀ i : Fin r, i.val < k → 0 ≤ s y i ∧ s y i < M := by
    intro k hk
    induction k with
    | zero => exact ⟨x,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨y,he,hb⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin r := ⟨k,hk⟩
      let a := ⌊s y i / M⌋
      obtain ⟨z,hz,hj,hi⟩ := h i ((M:ℤ)*(-a))
      have hc : z ∈ Γ := by
        refine hΓ z ?_
        intro j
        refine ⟨if j = i then -a else 0,?_⟩
        by_cases h' : j = i <;> simp [hz,h']
      refine ⟨y*z,(QuotientGroup.mk_mul_of_mem y hc).trans he,?_⟩
      intro j hj'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt|heq
      · rw [hj y j hlt]
        exact hb j hlt
      rw [show j = i from Fin.ext heq,hi,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
      have ha : (a:ℝ) ≤ s y i / M := Int.floor_le _
      have h₁ : s y i / M < (a:ℝ)+1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ hm] at ha
      rw [div_lt_iff₀ hm] at h₁
      constructor <;> linarith
  obtain ⟨y,he,hb⟩ := hh r le_rfl
  refine ⟨y,he,(pi_norm_le_iff_of_nonneg hm.le).mpr ?_⟩
  intro i
  obtain ⟨ha,hb⟩ := hb i i.isLt
  rw [Real.norm_eq_abs,abs_of_nonneg ha]
  exact hb.le

variable [PseudoMetricSpace G]

theorem Axes.section_bound (h : Axes s) (hΓ : Contains s Γ M) (hM : 0 < M)
    (hL : ∀ x y, ‖s x‖ ≤ M → ‖s y‖ ≤ M → dist x y ≤ L * ‖s x - s y‖) :
    Nonempty (SectionBound Γ r (L*M)) := by
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have h₁ (x : G ⧸ Γ) : ∃ y : G, (y : G ⧸ Γ) = x ∧ ‖s y‖ ≤ M := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective x
    exact h.reduce hΓ hM z
  choose f he hf using h₁
  refine ⟨⟨f,he,fun x => (M:ℝ)⁻¹ • s (f x),?_,?_⟩⟩
  · intro x
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),inv_mul_le_iff₀ hm,mul_one]
    exact hf x
  intro x y
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),Nat.cast_mul,
    ← mul_assoc,mul_assoc (L:ℝ),mul_inv_cancel₀ hm.ne',mul_one]
  exact hL _ _ (hf x) (hf y)

end Lifting
end SarnakK.PrimeTransfer.MarkWave
