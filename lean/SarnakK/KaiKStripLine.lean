module

public import SarnakK.KaiKStripSplit

/-!
# Integer lines meeting a norm cutoff

When a strict polynomial inequality fails for the first time, the
closed integer step contains a root. Taking ceilings assigns distinct
steps distinct roots even at the endpoints. For the absolute norm the
regular representation gives a polynomial of degree at most [K:ℚ].
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Vaughan
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "IdlK" => Ideal (𝓞 K)
local notation "R" => 𝓞 K

variable {I T : Ideal (𝓞 K)} {a : 𝓞 K} {L : ℝ}

local notation "dK" => Module.finrank ℚ K

open Polynomial

def Departures (f : ℕ → Prop) (b : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ b ∧ ∀ i : ℕ, f i → ¬ f (i+1) → i ∈ S

theorem Departures.and {f g : ℕ → Prop} {b c : ℕ} (hf : Departures f b)
    (hg : Departures g c) : Departures (fun i => f i ∧ g i) (b+c) := by
  obtain ⟨S,hs,h⟩ := hf
  obtain ⟨T,ht,k⟩ := hg
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add hs ht),?_⟩
  rintro i ⟨hi,hj⟩ hn
  by_cases he : f (i+1)
  · exact Finset.mem_union_right _ (k i hj fun hg => hn ⟨he,hg⟩)
  exact Finset.mem_union_left _ (h i hi he)

theorem departures_poly {f : ℕ → Prop} {b : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ b)
    (he : ∀ i : ℕ, f i ↔ 0 < p.eval (i:ℝ)) : Departures f b := by
  refine ⟨p.roots.toFinset.image (fun x => ⌈x⌉₊ - 1),
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' p).trans hp)),?_⟩
  intro i hi hj
  have h₁ := (he i).mp hi
  have h₂ := le_of_not_gt (mt (he (i+1)).mpr hj)
  have hn : p ≠ 0 := by
    intro heq
    simp [heq] at h₁
  obtain ⟨x,⟨hl,hr⟩,hx⟩ := intermediate_value_Icc'
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ i)) p.continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p.eval (↑(i+1:ℕ))) (p.eval i) from ⟨h₂,h₁.le⟩)
  have hs : (i:ℝ) < x := hl.lt_of_ne (fun heq => h₁.ne' (heq.symm ▸ hx))
  have hc : ⌈x⌉₊ = i+1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr ⟨by simpa using hs,hr⟩
  exact Finset.mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hx),by simp [hc]⟩

theorem norm_line (x t : R) :
    ∃ p : ℝ[X], p.natDegree ≤ dK ∧
      ∀ i : ℕ, ((Ideal.span {x + i • t}).absNorm:ℝ) = |p.eval (i:ℝ)| := by
  let B := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  let M := Algebra.leftMulMatrix B
  let p (k j : Fin dK) : ℝ[X] := C ((M x k j:ℤ):ℝ) + X*C ((M t k j:ℤ):ℝ)
  have h (k j : Fin dK) : (p k j).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_C_le ..).trans (by simp)))
  refine ⟨∑ σ : Equiv.Perm (Fin dK),
    C ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ j, p (σ j) j,?_,?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
      (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans ?_)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h (σ j) j)
  intro i
  rw [Ideal.absNorm_span_singleton,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,
    Algebra.norm_eq_matrix_det B,Matrix.det_apply',map_add,map_nsmul]
  simp only [p,M,eval_finsetSum,eval_mul,eval_prod,eval_add,eval_X,eval_C,Int.cast_id,
    Matrix.add_apply,Matrix.smul_apply,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_add]
  simp only [nsmul_eq_mul,Int.cast_natCast,Int.cast_mul]

theorem departures_norm (x t : R) (m j : ℕ) :
    Departures (fun i => j < (Ideal.span {x + i • t}).absNorm * m) (2*dK) := by
  obtain ⟨p,hp,he⟩ := norm_line x t
  refine departures_poly ((p*C (m:ℝ))^2 - C ((j:ℝ)^2)) ?_ ?_
  · exact (natDegree_sub_le ..).trans (max_le (natDegree_pow_le.trans
      (Nat.mul_le_mul_left _ ((natDegree_mul_C_le ..).trans hp))) (by simp))
  intro i
  simp only [eval_sub,eval_pow,eval_mul,eval_C,sub_pos,sq_lt_sq,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),← he]
  exact_mod_cast Iff.rfl

end SarnakK.PrimeClasses.Kai.Vaughan
