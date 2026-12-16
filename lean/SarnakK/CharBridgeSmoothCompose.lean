module

public import SarnakK.CharBridgeSmooth

/-! # Derivative estimates under affine changes of variable and composition -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Set Metric
open scoped Classical ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace PolySmooth

private theorem sum_rule {f g h : ℕ → E → F} (hf : PolySmooth f) (hg : PolySmooth g)
    (hs : ∀ u, ContDiff ℝ ∞ (h u))
    (he : ∀ u i x, ‖iteratedFDeriv ℝ i (h u) x‖ ≤
      ‖iteratedFDeriv ℝ i (f u) x‖ + ‖iteratedFDeriv ℝ i (g u) x‖) :
    PolySmooth h := by
  refine ⟨hs,?_⟩
  intro R hR n
  obtain ⟨A,hA,m,ha⟩ := hf.bound R hR n
  obtain ⟨B,hB,k,hb⟩ := hg.bound R hR n
  have hA' := zero_lt_one.trans_le hA
  have hB' := zero_lt_one.trans_le hB
  refine ⟨A+B,by linarith,m+k,?_⟩
  intro u i hi x hx
  rw [add_mul]
  have hu : 1 ≤ (u:ℝ)+1 := by simp
  refine (he u i x).trans (add_le_add ((ha u i hi x hx).trans ?_) ((hb u i hi x hx).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) hA'.le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega)) hB'.le

theorem add {f g : ℕ → E → F} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun u x => f u x + g u x) := by
  refine sum_rule hf hg (fun u => (hf.smooth u).add (hg.smooth u)) ?_
  intro u i x
  change ‖iteratedFDeriv ℝ i (f u + g u) x‖ ≤ _
  rw [iteratedFDeriv_add ((hf.smooth u).of_le (by simp)) ((hg.smooth u).of_le (by simp)),Pi.add_apply]
  exact norm_add_le _ _

theorem sub {f g : ℕ → E → F} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun u x => f u x - g u x) := by
  refine sum_rule hf hg (fun u => (hf.smooth u).sub (hg.smooth u)) ?_
  intro u i x
  change ‖iteratedFDeriv ℝ i (f u - g u) x‖ ≤ _
  rw [iteratedFDeriv_sub ((hf.smooth u).of_le (by simp)) ((hg.smooth u).of_le (by simp)),Pi.sub_apply]
  exact norm_sub_le _ _

theorem compose {f : ℕ → E → F} {g : ℕ → F → G} (hf : PolySmooth f)
    (hg : ∀ u, ContDiff ℝ ∞ (g u))
    (hb : ∀ (R : ℝ), 0 ≤ R → ∀ n : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∃ k : ℕ,
      ∀ (u i : ℕ), i ≤ n → ∀ x : E, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ i (g u) (f u x)‖ ≤ B*((u:ℝ)+1)^k) :
    PolySmooth (fun u x => g u (f u x)) := by
  refine ⟨fun u => (hg u).comp (hf.smooth u),?_⟩
  intro R hR n
  obtain ⟨A,hA,m,ha⟩ := hf.bound R hR n
  obtain ⟨B,hB,k,hb'⟩ := hb R hR n
  have hA' := zero_lt_one.trans_le hA
  have hB' := zero_lt_one.trans_le hB
  have hfact : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨n.factorial * B * A^n,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hfact hB) (one_le_pow₀ hA),
    k+m*n,?_⟩
  intro u i hi x hx
  have hu : 1 ≤ (u:ℝ)+1 := by simp
  have hd := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (n := m) hu)
  refine (norm_iteratedFDeriv_comp_le (hg u) (hf.smooth u)
    (by simp : i ≤ (∞:ℕ∞ω)) x (fun j hj => hb' u j (hj.trans hi) x hx)
    (fun j h₁ hj => (ha u j (hj.trans hi) x hx).trans (le_self_pow₀ hd (by omega)))).trans ?_
  calc
    _ ≤ (n.factorial:ℝ) * (B*((u:ℝ)+1)^k) * (A*((u:ℝ)+1)^m)^n := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (pow_le_pow_right₀ hd hi) (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le hi
    _ = _ := by rw [mul_pow,pow_add,pow_mul]; ring

theorem comp_fixed [FiniteDimensional ℝ E] {g : ℕ → F → G} (hg : PolySmooth g)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    PolySmooth (fun u x => g u (f x)) := by
  refine (fixed hf).compose hg.smooth ?_
  intro R hR n
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨A,hA,k,h⟩ := hg.bound (max 0 B) (le_max_left _ _) n
  exact ⟨A,hA,k,fun u i hi x hx => h u i hi _
    ((hB x (by rwa [mem_closedBall,dist_zero_right])).trans (le_max_right _ _))⟩

end PolySmooth
end SarnakK.Hecke