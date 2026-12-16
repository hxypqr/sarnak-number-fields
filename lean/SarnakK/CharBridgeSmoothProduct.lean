module

public import SarnakK.CharBridgeSmooth

/-! # Polynomial derivative estimates for products and evaluations -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set Metric
open scoped Classical ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace PolySmooth

private theorem leibniz {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {f : ℕ → E → F} {g : ℕ → E → G} {h : ℕ → E → J}
    (hf : PolySmooth f) (hg : PolySmooth g) (hs : ∀ u, ContDiff ℝ ∞ (h u))
    (he : ∀ u x n, ‖iteratedFDeriv ℝ n (h u) x‖ ≤ ∑ i ∈ Finset.range (n+1),
      (n.choose i:ℝ) * ‖iteratedFDeriv ℝ i (f u) x‖ * ‖iteratedFDeriv ℝ (n-i) (g u) x‖) :
    PolySmooth h := by
  refine ⟨hs,?_⟩
  intro R hR n
  obtain ⟨A,hA,m,ha⟩ := hf.bound R hR n
  obtain ⟨B,hB,k,hb⟩ := hg.bound R hR n
  have hA' := zero_lt_one.trans_le hA
  have hB' := zero_lt_one.trans_le hB
  refine ⟨2^n*A*B,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) hB,m+k,?_⟩
  intro u i hi x hx
  refine (he u x i).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) * (A*((u:ℝ)+1)^m) * (B*((u:ℝ)+1)^k) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha u j (by omega) x hx) (Nat.cast_nonneg _))
        (hb u _ (by omega) x hx) (norm_nonneg _) (by positivity)
    _ = 2^i*A*B*((u:ℝ)+1)^(m+k) := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,pow_add]
      push_cast
      ring
    _ ≤ _ := by gcongr; norm_num

theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → E → A}
    (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun u x => f u x * g u x) :=
  leibniz hf hg (fun u => (hf.smooth u).mul (hg.smooth u))
    (fun u x n => norm_iteratedFDeriv_mul_le (hf.smooth u) (hg.smooth u) x (by simp))

theorem smul {f : ℕ → E → ℝ} {g : ℕ → E → F} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun u x => f u x • g u x) :=
  leibniz hf hg (fun u => (hf.smooth u).smul (hg.smooth u))
    (fun u x n => norm_iteratedFDeriv_smul_le (hf.smooth u) (hg.smooth u) x (by simp))

theorem eval {f : ℕ → E → F →L[ℝ] G} {g : ℕ → E → F}
    (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun u x => (f u x) (g u x)) :=
  leibniz hf hg (fun u => (hf.smooth u).clm_apply (hg.smooth u))
    (fun u x n => norm_iteratedFDeriv_clm_apply (hf.smooth u) (hg.smooth u) x (by simp))

theorem prod [FiniteDimensional ℝ E] {ι : Type} {s : Finset ι} {f : ι → ℕ → E → ℝ}
    (hf : ∀ j ∈ s, PolySmooth (f j)) : PolySmooth (fun u x => ∏ j ∈ s, f j u x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fixed contDiff_const
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end PolySmooth
end SarnakK.Hecke