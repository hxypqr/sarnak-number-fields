module

public import SarnakK.RowSignBand

/-!
# An explicit packing bound in integral coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

theorem cube_packing {α : Type} [Fintype α] {d : ℕ} (v : α → Fin d → ℝ)
    {R : ℝ} (hb : ∀ i, ‖v i‖ ≤ R) (hs : ∀ i j, i ≠ j → 1 ≤ ‖v i - v j‖) :
    Fintype.card α ≤ (2 * ⌈R⌉₊ + 1)^d := by
  let m := ⌈R⌉₊
  let B := Finset.Icc (-(m:ℤ)) (m:ℤ)
  have hB : B.card = 2*m+1 := by unfold B; rw [Int.card_Icc]; omega
  have hmem (i : α) (j : Fin d) : ⌊v i j⌋ ∈ B := by
    have hi := ((norm_le_pi_norm (v i) j).trans (hb i)).trans
      (show R ≤ (m:ℝ) from Nat.le_ceil _)
    rw [Real.norm_eq_abs,abs_le] at hi
    refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hi.1),?_⟩
    have ht : (⌊v i j⌋:ℝ) ≤ (m:ℝ) := (Int.floor_le _).trans hi.2
    exact_mod_cast ht
  let f (i : α) (j : Fin d) : ↥B := ⟨_,hmem i j⟩
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    refine (hs i j hn).not_gt ?_
    rw [pi_norm_lt_iff zero_lt_one]
    intro k
    have h : ⌊v i k⌋ = ⌊v j k⌋ := congrArg Subtype.val (congrFun he k)
    have h' := congrArg (Int.cast (R := ℝ)) h
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith only [h',Int.floor_le (v i k),Int.floor_le (v j k),
      Int.lt_floor_add_one (v i k),Int.lt_floor_add_one (v j k)]
  exact (Fintype.card_le_of_injective f hinj).trans_eq (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hB])

variable {e : Coordinates K} {I P : Finset (𝓞 K)} {Q C : ℝ}
local notation "dK" => Module.finrank ℚ K

theorem Band.packing (b : Band e P Q C) {h : ℕ} (hh : 0 < h)
    (hs : SeparatedCentres I h) (S : Finset ↥I) (z : V) {R : ℝ}
    (hw : ∀ x ∈ S, ‖rawTime e x.val - z‖ ≤ R*h) :
    S.card ≤ (2*⌈C*R⌉₊+1)^dK := by
  have hc := b.one
  have hh' : 0 < (h:ℝ) := by positivity
  let v (x : ↥S) := (C/(h:ℝ)) • (rawTime e x.val.val - z)
  rw [← Fintype.card_coe]
  apply cube_packing v
  · intro x
    rw [show v x = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ C/(h:ℝ))]
    exact (mul_le_mul_of_nonneg_left (hw x.val x.property) (by positivity : 0 ≤ C/(h:ℝ))).trans_eq
      (by field_simp)
  intro x y hxy
  unfold v
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ C/(h:ℝ)),div_mul_eq_mul_div,one_le_div hh']
  exact b.separate hs x.val y.val (mt Subtype.ext hxy)

end SarnakK.SimLift
