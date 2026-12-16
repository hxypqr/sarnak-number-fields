module

public import SarnakK.RaisingBridgeLists

/-!
# A quadratic bound on table entropy

Weighting by normalized prime weights preserves the uniform bound
on each alphabet. Its implicit constant is independent of both the
selected primes and the lower cube side.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open OrdinaryLaw Real

theorem table_cost_explicit (e : Coordinates K) (M : ℝ) (k l : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    let A := ((tiles e (M+1)).card : ℝ)
    let F := (dK:ℝ) + (dK*B + A*(1 + (l:ℝ)*k*B))
    0 < F ∧ ∀ {i h : ℕ} {P : Finset (𝓞 K)} {T : Type}
      [Fintype T] [Nonempty T],
    0 < h → log h ≤ B*((i:ℝ)+1) → Fintype.card T ≤ h^k →
    P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) → P ⊆ annulus K 2 (2^i : ℕ) →
    (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin (l*(i+1)) → T) d) ≤
      F*((i:ℝ)+1)^2 := by
  let A := ((tiles e (M+1)).card : ℝ)
  let F := (dK:ℝ) + (dK*B + A*(1 + (l:ℝ)*k*B))
  have hd : 0 < dK := Module.finrank_pos
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨by positivity,?_⟩
  intro i h P T _ _ hh hlog hT hne hp hsub
  have hx : 1 ≤ (i:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx' := le_self_pow₀ hx (by decide : 2 ≠ 0)
  have hl : log ((cube e h).card) ≤ (dK:ℝ)*B*((i:ℝ)+1)^2 := by
    rw [card_cube,Nat.cast_pow,log_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hlog.trans (mul_le_mul_of_nonneg_left hx' hB)) (Nat.cast_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (log_list_option (l := l) hT hlog) hA
  have hcost (d : ↥P) : tableCost e h M (Fin (l*(i+1)) → T) d ≤ F*((i:ℝ)+1)^2 := by
    have hm := (log_prime_bound (hp d.val d.property) (hsub d.property)).trans
      (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg _))
    unfold tableCost F
    rw [add_mul,add_mul,mul_assoc A]
    exact add_le_add hm (add_le_add hl hu)
  calc
    _ ≤ ∑ d : ↥P, primeWeight P d.val * (F*((i:ℝ)+1)^2) := Finset.sum_le_sum
      fun d _ => mul_le_mul_of_nonneg_left (hcost d) (primeWeight_nonneg _ _)
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_coe_sort P (primeWeight P),primeWeight_sum hne hp,one_mul]

theorem table_cost_bound (e : Coordinates K) (M : ℝ) (k l : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ F : ℝ, 0 < F ∧ ∀ {i h : ℕ} {P : Finset (𝓞 K)} {T : Type}
      [Fintype T] [Nonempty T],
    0 < h → log h ≤ B*((i:ℝ)+1) → Fintype.card T ≤ h^k →
    P.Nonempty → (∀ p ∈ P, Prime (Ideal.span {p})) → P ⊆ annulus K 2 (2^i : ℕ) →
    (∑ d : ↥P, primeWeight P d.val * tableCost e h M (Fin (l*(i+1)) → T) d) ≤
      F*((i:ℝ)+1)^2 :=
  ⟨_,table_cost_explicit e M k l hB⟩

end SarnakK.PrimeTransfer
