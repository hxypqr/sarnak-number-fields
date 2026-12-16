module

public import SarnakK.EdgeParseval

/-!
# A summable majorant for spectral slices with polynomial cardinality
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {Ω : Type}

theorem finite_slice_majorant {ι : Type} (S : ι → Finset Ω) (F : ι → ℝ)
    (hn : ∀ i, 0 ≤ F i) (hs : Summable (fun i => ((S i).card:ℝ) * F i)) :
    ∃ M : Ω → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧ ∀ i x, x ∈ S i → F i ≤ M x := by
  let f (p : ι × Ω) := if p.2 ∈ S p.1 then F p.1 else 0
  have h0 : 0 ≤ f := fun p => ite_nonneg (hn _) le_rfl
  have hf (i : ι) (x : Ω) (hx : x ∉ S i) : f (i,x) = 0 := ite_eq_right hx
  have h : Summable f := by
    refine (summable_prod_of_nonneg h0).mpr ⟨fun i => summable_of_ne_finset_zero (hf i),
      hs.congr fun i => ?_⟩
    rw [tsum_eq_sum (hf i)]
    simp [f]
  refine ⟨fun x => ∑' i, f (i,x),h.prod_symm.prod,
    fun x => tsum_nonneg fun i => h0 (i,x),fun i x hx => ?_⟩
  change F i ≤ ∑' j, f (j,x)
  have hu : Summable fun j => f (j,x) := h.prod_symm.prod_factor x
  exact (show F i = f (i,x) from (ite_eq_left hx).symm).trans_le
    (hu.le_tsum i (fun j _ => h0 (j,x)))

theorem two_series :
    Summable (fun n : ℕ => 1 / (1+(n:ℝ))^2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using h

theorem slice_majorant {d : ℕ} {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (S : ℕ × ℕ → Finset Ω)
    (hs : ∀ p, ((S p).card:ℝ) ≤ A*(1+(p.1:ℝ))^d) :
    ∃ M : Ω → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ p x, x ∈ S p → B/(1+(p.1:ℝ))^(d+2)/(1+(p.2:ℝ))^2 ≤ M x := by
  refine finite_slice_majorant S _ (fun _ => by positivity) ?_
  have h := (two_series.mul_of_nonneg two_series (fun _ => by dsimp; positivity)
    (fun _ => by dsimp; positivity)).mul_left (A*B)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) h
  refine (mul_le_mul_of_nonneg_right (hs p) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

end SarnakK.Frequency
