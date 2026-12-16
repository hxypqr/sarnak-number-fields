module

public import SarnakK.RealizeKLocal
public import SarnakK.CornerColour

/-!
# Uniform mass of a Bohr neighbourhood

Colour the real and imaginary parts of each selected character.
Every nonempty colour class translates into the prescribed neighbourhood.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators ComplexConjugate _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] {δ : ℝ} {f : G → ℂ}

theorem mass_of_colour {I : Type} [Fintype I] (π : G → I) {A : Set G}
    (hπ : ∀ x y, π x = π y → x-y ∈ A) :
    1 ≤ Fintype.card I * density A := by
  let B := Finset.univ.filter fun x => x ∈ A
  have h (i : I) : (Finset.univ.filter fun x => π x = i).card ≤ B.card := by
    by_cases hi : ∃ y, π y = i
    · obtain ⟨y,rfl⟩ := hi
      apply Finset.card_le_card_of_injOn (fun x => x-y)
      · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hπ x y (Finset.mem_filter.mp hx).2⟩
      exact (Equiv.subRight y).injective.injOn
    push Not at hi
    simp [hi]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ π,
    Finset.filter_eq_self.mpr (fun _ _ => Finset.mem_univ _),Finset.card_univ,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at h₁
  rw [density,Fintype.expect_eq_sum_div_card,Finset.sum_boole,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h₁

theorem character_distance (χ : AddChar G ℂ) (x y : G) : ‖χ (x-y)-1‖ = ‖χ x-χ y‖ := by
  rw [← mul_one ‖χ (x-y)-1‖,← AddChar.norm_apply χ y,← norm_mul,sub_mul,one_mul,
    ← χ.map_add_eq_mul,sub_add_cancel]

theorem bohr_mass (S : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    (ρ/100)^(2*S.card) ≤ density (bohr S ρ) := by
  let m := ⌈2/ρ⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : (m:ℝ)⁻¹ + (m:ℝ)⁻¹ ≤ ρ := by
    rw [← two_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hρ).mp (Nat.le_ceil _)
  obtain ⟨φ,hφ⟩ := Malcev.unit_interval_colour hm
  let π : G → ↥S → Fin (2*m+1) × Fin (2*m+1) :=
    fun x χ => (φ (χ.val x).re,φ (χ.val x).im)
  have hπ (x y : G) (h : π x = π y) : x-y ∈ bohr S ρ := by
    intro χ hχ
    have he := congrFun h (⟨χ,hχ⟩ : ↥S)
    rw [character_distance]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    refine (add_le_add (hφ _ _ ?_ ?_ (congrArg Prod.fst he))
      (hφ _ _ ?_ ?_ (congrArg Prod.snd he))).trans hm'
    · exact (Complex.abs_re_le_norm _).trans_eq (χ.norm_apply _)
    · exact (Complex.abs_re_le_norm _).trans_eq (χ.norm_apply _)
    · exact (Complex.abs_im_le_norm _).trans_eq (χ.norm_apply _)
    exact (Complex.abs_im_le_norm _).trans_eq (χ.norm_apply _)
  have hh := mass_of_colour π hπ
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,← sq,
    ← pow_mul,Nat.cast_pow] at hh
  have h₀ : 0 < ((2*m+1:ℕ):ℝ) := by positivity
  have h₁ : ρ/100 ≤ 1/((2*m+1:ℕ):ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) h₀]
    have hu : (m:ℝ) < 2/ρ+1 := Nat.ceil_lt_add_one (by positivity)
    have hv := (lt_div_iff₀ hρ).mp (show (m:ℝ)-1 < 2/ρ by linarith)
    push_cast
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h₁ _).trans ?_
  rw [div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm]
  exact hh

end SarnakK.Hecke.CoordinateInverse.Derivative
