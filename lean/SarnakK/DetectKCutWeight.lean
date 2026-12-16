module

public import SarnakK.DetectKCut

/-! # Choosing a short direction at the largest active filtration weight -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B C : ℕ} {k : I → ℤ}
    {V : Submodule ℝ (I → ℝ)}


theorem cut_bound (hb : 2 ≤ B) (hc : C ≤ B) : cutCost r B C ≤ B^(r+5) := by
  have h₁ : 2*(r*(C*B)*B) ≤ B^(r+4) := by
    calc
      _ ≤ B*(B^r*(B*B)*B) := Nat.mul_le_mul hb (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (exp_dom hb _) (Nat.mul_le_mul_right _ hc)))
      _ = _ := by ring
  have h₂ : B ≤ B^(r+4) := Nat.le_self_pow (by omega) _
  exact (Nat.add_le_add h₁ h₂).trans (by rw [← Nat.mul_two,pow_succ B (r+4)]; gcongr)

def mask (S : Finset I) : Submodule ℝ (I → ℝ) where
  carrier := {x | ∀ i ∈ S, x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  zero_mem' := by intro _ _; rfl
  smul_mem' := by
    intro c x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

theorem form_axis (i : I) (x : I → ℝ) : form (Pi.single i 1) x = x i := by
  change (∑ j, ((Pi.single i 1 : I → ℤ) j:ℝ) * x j) = x i
  simp [Pi.single_apply]

theorem plane.mask (h : plane B V) (hr : Fintype.card I ≤ r) (hb : 2 ≤ B) (S : Finset I) :
    plane (B^((r+5)^S.card)) (V ⊓ Short.mask S) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : Short.mask (∅ : Finset I) = ⊤ := by
      ext v
      change (∀ i ∈ (∅ : Finset I), v i = 0) ↔ _
      simp
    simpa only [he,inf_top_eq,Finset.card_empty,pow_zero,pow_one] using h
  | @insert i S hi ih =>
    have he : V ⊓ Short.mask (insert i S) =
        (V ⊓ Short.mask S) ⊓ LinearMap.ker (form (Pi.single i 1)) := by
      ext v
      simp only [Submodule.mem_inf,LinearMap.mem_ker,form_axis]
      change v ∈ V ∧ (∀ j ∈ insert i S, v j = 0) ↔ (v ∈ V ∧ (∀ j ∈ S, v j = 0)) ∧ v i = 0
      rw [Finset.forall_mem_insert]
      tauto
    have hk : size 1 (Pi.single i 1) := by
      intro j
      rw [Pi.single_apply]
      split <;> simp
    have h₁ := hb.trans (Nat.le_self_pow (show (r+5)^S.card ≠ 0 by positivity) _)
    rw [he,Finset.card_insert_of_notMem hi,pow_succ (r+5),pow_mul]
    exact (ih.cut hr hk).mono (cut_bound h₁ (by omega))

def low (w : I → ℕ) (d : ℕ) := mask (Finset.univ.filter fun i => w i < d)

theorem mem_low {w : I → ℕ} {d : ℕ} {v : I → ℝ} :
    v ∈ low w d ↔ starts w d v := by
  change (∀ i ∈ Finset.univ.filter (fun i => w i < d), v i = 0) ↔ _
  simp [starts]

theorem plane.low (h : plane B V) (hr : Fintype.card I ≤ r) (hb : 2 ≤ B)
    (w : I → ℕ) (d : ℕ) : plane (B^((r+5)^r)) (V ⊓ Short.low w d) := by
  refine (h.mask hr hb _).mono ?_
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega)
    ((Finset.card_le_univ _).trans hr))

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Short
