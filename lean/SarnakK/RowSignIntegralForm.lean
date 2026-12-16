module

public import SarnakK.RowSignMarks

/-!
# Integral coordinate forms for the horizontal alternative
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

open TwoStep
open ColourMatrix (column)
variable {r d : ℕ}
local notation "U" => (Fin r → ℝ)
local notation "Zr" => (Fin r → ℤ)
local notation "PathV" => ((Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ)

variable {e : Coordinates K}

variable {A : Stage e r} {x y z a b c p q : 𝓞 K} {T : ℝ} {k : ℕ}
    {E F : (Fin (Module.finrank ℚ K) → ℝ) → (Fin r → ℝ) × ℝ}
    {u v : Fin r → ℤ} {D P : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem SkewLaw.integral_form (L : SkewLaw r) (s : Zr) :
    ∃ w : Zr, (∀ i, |(w i:ℝ)| ≤ 2*L.scale*‖column s‖) ∧
      ∀ x : Fin r → ℝ, form L.B (column s) x = ∑ i, (w i:ℝ) * x i := by
  let b := Pi.basisFun ℝ (Fin r)
  have he (i : Fin r) : column (Pi.single i 1) = b i := by
    ext j
    simp [column,b,Pi.basisFun_apply,Pi.single_apply]
  choose n hn using fun i : Fin r => L.int (Pi.single i 1) s
  have hn' (i : Fin r) : L.B (b i) (column s) = (n i:ℝ) := by rw [← he]; exact hn i
  have hb (i : Fin r) : ‖b i‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    simp only [b,Pi.basisFun_apply,Pi.single_apply]
    split <;> simp
  refine ⟨fun i => 2*n i,?_,?_⟩
  · intro i
    rw [Int.cast_mul,Int.cast_ofNat,← hn',abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left ((L.bound (b i) _).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right L.pos (hb i)) (norm_nonneg _)))
      (by norm_num)
  intro x
  conv_lhs => rw [← b.sum_repr x,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,Int.cast_mul,Int.cast_ofNat]
  change x i * (2 * L.B (b i) (column s)) = _
  rw [hn']
  ring

theorem SkewLaw.form_witness (L : SkewLaw r) {s : Zr} (hs : s ∈ L.forms T k) :
    ∃ w : Zr, w ≠ 0 ∧ (∀ i, |(w i:ℝ)| ≤ 2*L.scale*⌈2*(T*2^k)⌉₊) ∧
      ∀ x : Fin r → ℝ, form L.B (column s) x = ∑ i, (w i:ℝ) * x i := by
  obtain ⟨w,hw,he⟩ := L.integral_form s
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hs
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
  have hb : ‖column s‖ ≤ (⌈2*(T*2^k)⌉₊:ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs,column]
    have hi : |s i| ≤ (⌈2*(T*2^k)⌉₊:ℤ) := abs_le.mpr ⟨hl i,hu i⟩
    exact_mod_cast hi
  refine ⟨w,?_,fun i => (hw i).trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) L.pos)),he⟩
  intro h
  apply hn
  ext x
  simp [he,h]

end SarnakK.SimLift
